# mhcheck: modular Hadamard checker for arbitrary matrices and moduli

Checks whether a ±1 matrix `H` of order `n` satisfies

    H Hᵀ ≡ n I  (mod M)

for any moduli you give: 128, 256, 512, odd moduli, or `0` for the exact Hadamard identity `H Hᵀ = n I`.
Columns (`Hᵀ H`) are checked separately, unless you pass `--rows-only`.

Every run also reports **g = gcd of all off-diagonal inner products**. This decides every modulus at
once: `H` passes mod `M` exactly when `M | g`, and `g = 0` means `H` is an exact Hadamard matrix.
For example, the 2876 mod-128 witness has `g = 128`, so it passes mod 128 and fails mod 256.

There are two independent implementations:

| Tool | Engine | Dependencies |
|---|---|---|
| `build/mhcheck` (C++20) | rows bit-packed into 64-bit words, inner product = `n − 2·popcount(x⊕y)`, multithreaded | standard library only |
| `mhcheck.py --engine numpy` | float64 BLAS product in row blocks, exact because every partial sum is an integer below 2⁵³; integrality is re-checked | numpy |
| `mhcheck.py --engine bigint` | Python ints used as bitsets with `bit_count` | standard library only |
| `mhcheck.py --engine both` | runs numpy and bigint and requires identical reports | numpy |

## Usage

```sh
make build
./build/mhcheck H.npy -m 128 -m 256              # C++
python3 mhcheck.py H.npz --key H -m 256 -m 0     # Python
python3 mhcheck.py H.txt -m 256 --engine both --json report.json --hist
```

Exit status: `0` if every requested check passes, `1` if some congruence fails, `2` for malformed
input (not square, an entry other than ±1, a bad dtype, a pickled object). Failing pairs are listed
lexicographically, as `(i,j)=inner product`; `--max-report K` sets how many.

**Input formats:**
- Raw packed rows with `--packed N`: `N` rows of `ceil(N/8)` bytes, where bit `j%8` (least significant
  first) of byte `j/8` is 1 when entry `j` is −1. Neither engine ever builds a dense matrix in this mode.
  The file size must be exact and the padding bits must be zero. Columns come from a bit-transpose of the
  actual rows; no separate columns file is read.
- `.npy` with an integer dtype (`i1`/`i2`/`i4`/`i8`/`u1`), either endianness, C or Fortran order. It is
  parsed by hand and never unpickled.
- `.npz`, Python only. Use `--key` when it holds more than one array.
- Text, one row per line, either `+-+-…` strings or integers separated by spaces or commas. `#` starts
  a comment.

## Tests

`make test` runs the suite normally and again under `python -O`. `make test-big` adds the order-2876
witness. The suite checks:
- that the three engines give identical JSON, histograms included;
- that small cases match a naive entry-by-entry `H Hᵀ` reference, diagonal included, for moduli 0–20;
- Sylvester and Paley matrices (exact), and `J − 2I` (g = n − 4, which exercises odd and composite moduli);
- that a single sign flip is caught;
- that six input formats give the same report;
- that malformed inputs are rejected;
- that the 2876 witness gives g = 128 and 882,088 failing row pairs mod 256, matching the audit.

**Speed (Apple Silicon, 10 cores):** packed order 45804, rows only: 48 s and 270 MB (C++), 103 s and
1.9 GB (numpy, streamed float32 tiles). Earlier figures: order 2876 in 0.5 s (C++) and 1.5 s (numpy). Order 8192 in 1.6 s (C++)
and 18 s (numpy).

## Scope

This verifies **one explicit matrix**. Verifying a *universal* mod-M theorem also needs:
- every exceptional witness checked this way;
- the couplings, the residue ledger, and the general lemmas checked separately (see
  `../independent_audit/` and `../lean/`; the Lean lemmas A–D already hold for any modulus M).

## Campaign: the matrices of the mod-128 proof

`python3 campaigns/verify_mod128.py` builds matrices from the audit's certificates and construction code
(`../independent_audit/src`). It then judges them with mhcheck alone; no audit verifier is called.
Results are in `reports/mod128/` (`results.jsonl`, `summary.json`, `campaign.log`).

1009 checks were run, 0 failed, in 20 minutes:
- **A.** The three exceptional witnesses and the supplied 2876 NPZ, checked by all three engines. All pass mod 128.
  The gcds are 1792 for 2396 (so it also passes mod 256), 128 for 2876 and 384 for 3004.
- **B.** All 201 base orders, checked by C++ and numpy. The 198 ordinary matrices are exact Hadamard; the 3 exceptional ones pass mod 128.
- **C.** Every composed or tensor order 4L ≤ 4000 not in the base set, plus the doublings of the exceptional orders (4792, 5752, 6008, 9584, 11504): 804 matrices, all passing mod 128.
