# Modular Hadamard matrices modulo 256 of every order divisible by four

This repository accompanies the paper *Modular Hadamard matrices modulo 256 of every order divisible
by four* (`paper/main.pdf`). It contains the Lean 4 formalization, the certificate data, an
independent matrix checker, and the scripts that regenerate every witness. The paper and a snapshot
of this repository are archived on Zenodo: https://doi.org/10.5281/zenodo.24713467.

**Theorem.** For every integer L ≥ 1 there is a matrix H ∈ {±1}^{4L×4L} with
H Hᵀ ≡ 4L·I (mod 256). The same holds two-sided, with Hᵀ H ≡ 4L·I (mod 256) as well.

The statement implies the corresponding statements for the moduli 2, 4, …, 128. The case
m = 128 is listed as open (Problem 10) in Egan, Kotsireas, London and Ó Catháin, *Recent progress in
the construction of Hadamard matrices*, arXiv:2610.27175 (2026).

**Concurrent work.** In late November 2026 the m = 128 case, and for one claim also m = 256, was
announced independently by others: J. Kline (all large orders, Zenodo 10.5281/zenodo.24421216),
M. Marosi (Lean proof for m = 128, https://github.com/Mapika/math) and Y. C. D. Li (m = 128 and 256,
Zenodo 10.5281/zenodo.24590879). We claim no priority for the one-sided statements; see Section 1.4
of the paper. The two-sided theorem and the replacement of 2026-dated inputs are not, to our
knowledge, covered there.

## Try it

Is the proof constructive? Yes. Give it a size and it builds the matrix. No searching.

[![Open in Colab](https://colab.research.google.com/assets/colab-badge.svg)](https://colab.research.google.com/github/syumdev/hadamard-mod256/blob/main/quickstart.ipynb)
(runs in your browser, nothing to install)

Or on your computer, with Python 3:

```sh
git clone https://github.com/syumdev/hadamard-mod256 && cd hadamard-mod256
pip install -r requirements.txt
python3 generate.py 684 --view
```

```
Order 684:
  start with base order 172: an ordinary Hadamard matrix (published)
  glue 4 matrices (3 of order 172, one of order 172) with a 1x1 corner removed from each: 3*171 + 171 = 684
  CHECK PASSED on all 233,586 pairs: rows all divisible by 512, columns all divisible by 512
  saved H_684.npy
  saved H_684.html (open it in a browser)
```

<img src="m256/generator/order684.png" width="300" alt="The matrix of order 684: four copies of one matrix on the diagonal, constant blocks elsewhere">

Open `H_684.html` and click any two rows or columns to see their dot product.

| Command | What it does |
|---|---|
| `python3 generate.py` | asks for a size, builds it, and writes the clickable page for sizes up to 2000 |
| `python3 generate.py 684` | builds it, checks every pair of rows and columns, and saves `H_684.npy` |
| `python3 generate.py 684 --view` | also writes the clickable page |
| `python3 generate.py 1000004 --explain` | prints the recipe without building anything |
| `python3 generate.py 12 --print` | prints the matrix |

Good sizes to try: 684 (four pieces glued), 2444 (glued along a 2x2 corner), 2876 (a modular base case), 4004 (glued twice).

**How it works.** Every size n = 4, 8, 12, ... goes one of three ways.
1. It is one of 1003 base sizes, which are built from stored data.
2. It is glued from smaller sizes with the composition lemma (Section 3 of the paper).
3. It is an even multiple of 4, and is doubled from a smaller size.

The check at the end only looks at the finished matrix, so you do not have to trust how it was built.

**Limits.**
- Up to 10,000, 199 of the 2,500 sizes use a published matrix that is too big to ship here. It is downloaded from math74.com and compared with a recorded sha256. `--offline` turns this off.
- A matrix of size n takes n² bytes, so sizes above 12,000 need `--max`. The recipe itself works for any size.
- The 1003 base sizes were the hard part; finding them took long searches. Those searches are not rerun here.

## What is proved in Lean

| Lean theorem | Statement | Hypotheses |
|---|---|---|
| `Hadamard256.universal256` | `∀ L, 0 < L → MHExists 256 (4 * L)` | none |
| `Hadamard256.universal256_two` | `∀ L, 0 < L → MH2Exists 256 (4 * L)` (rows and columns) | none |
| `Hadamard256.Ind.universal256_ind_of` | the first statement, proved without any certificate that uses a matrix or ingredient dated 2026 (32 of the 33 base orders with 2026-dated inputs replaced) | `MHExists 256 668` only |

`MHExists M n` means there is `H : Matrix (Fin n) (Fin n) ℤ` with ±1 entries and `H * Hᵀ ≡ n • 1`
entrywise mod `M` (`lean/Hadamard128/Basic.lean`).

**Trust base.**
- **Standard axioms.** The general lemmas use only `propext`, `Classical.choice` and `Quot.sound`. These include composition, residue induction, Paley I/II, the Goethals–Seidel arrays, Miyamoto, Cooper–Wallis, inflation and realification, plus the soundness theorem of every certificate checker.
- **Finite certificates.** Each certificate is evaluated with `native_decide`, so it appears in `#print axioms` as a `..._native.native_decide.ax_*` axiom. `universal256` has 755 of them. This trusts the Lean compiler and the C toolchain, in addition to the kernel.
- **Audit.** `lean/scripts/check_axioms.py` checks every theorem's axioms against whitelists generated from the certificate files. For the independent theorem it also proves that no certificate of the 33 excluded orders is used.

## Verifying

### 1. Lean (main check)

Requirements: [elan](https://github.com/leanprover/elan). The toolchain in `lean/lean-toolchain`, Lean
4.37.0-rc1, is installed automatically. Mathlib is fetched by Lake.

```sh
cd lean
lake exe cache get          # prebuilt Mathlib
lake build                  # all libraries; see "Build cost" below
python3 scripts/check_axioms.py   # axiom audit; prints "AXIOM AUDIT PASS"
```

Build cost: about 7,958 Lake jobs. A fresh-clone build on a 10-core Apple Silicon laptop took 65 minutes
wall-clock (about 6.7 CPU-hours) and needs about 10 GB of disk. The audit then printed `AXIOM AUDIT PASS`.
See `lean/logs/FRESH_CLONE_VERIFICATION.md`.

### 2. Matrices (independent of Lean)

Requirements: python3 with numpy, and a C++20 compiler.

```sh
./reproduce.sh --check          # add --lean to also build the Lean proof and run the axiom audit
```

This builds the checker `verifier/` and runs its unit tests. It then rebuilds, from their recorded
certificates, the 24 witnesses that replace 2026-dated inputs (20 in `m256/own2026`, 4 in
`m256/independent2026`), into an output directory that is emptied first. The rebuilt set is
compared with the manifest `m256/replacement_manifest.json`. The run fails if an expected order is
missing, an unexpected witness is present, the count is not 24, or a sha256 differs. With
`--check`, every witness in the manifest is also checked mod 256 on all row pairs and all column
pairs, and the run fails if any is rejected. With `--lean`, the run also fails if a theorem uses an
axiom outside the audited whitelist. The searches
that found these certificates are described in `m256/own2026/agents/<n>/REPORT.md`. They are not
rerun. The other 8 replaced orders (7612, 9708, 12220, 13516, 14996, 17876, 30956, 36844) are
certified in Lean from compact certificates generated in `m256/provenance/`.

The 151 modular base witnesses are rebuilt and checked by `m256/campaign_witnesses.py` (hours of
CPU). The 852 classical matrices are rebuilt by `m256/classical/`. The checks in the paper ran both
`verifier/` engines on all row pairs and all column pairs; the results are in `m256/REPORT.md`.

### 3. Paper

```sh
cd paper && tectonic main.tex     # or: latexmk -pdf main.tex
```

## Layout

| Path | Content |
|---|---|
| `paper/` | the manuscript (LaTeX source and PDF) |
| `lean/` | the Lean 4 project |
| `lean/Hadamard128`, `Hadamard256`, `Paley`, `Hadamard256Infl`, `L4`, `Miyamoto`, `CW` | general lemmas, the ledger and the 1003 base orders |
| `lean/Two` | the two-sided theorem |
| `lean/Ind`, `lean/Prov` | replacement certificates for the 33 base orders with 2026-dated inputs, and the independent theorem |
| `verifier/` | `mhcheck`, the independent modular Hadamard checker (C++ and Python), with tests |
| `kit256/` | the original verification kit, unmodified: the proof source (`UNIVERSAL256_PROOF.md`), the ledger, the base-order indices and the witness builders for the 151 modular base certificates |
| `m256/` | the verification campaign; `m256/README.md` is the index and `m256/REPORT.md` the status of every check |
| `generate.py`, `quickstart.ipynb` | build and check a matrix of any size (see *Try it*) |
| `reproduce.sh` | rebuilds and checks the witnesses that replace 2026-dated inputs |
| `ARCHIVE.md` | the separate archive of run logs and raw search outputs |

## Status and limits

- **Not peer reviewed.** The paper and the formalization have not yet been peer reviewed.
- **`native_decide`.** Kernel-only evaluation of the largest certificates was not attempted.
- **Order 668.** It is the only base order without a certificate independent of the August 2026
  announcement of Alpöge, Voinov and Reynolds-Haertle. That announced matrix is checked exactly and
  used by `universal256`, so the main theorem is unconditional. See the paper, Section 7.
- **Data transcribed from a 2026 file.** 233 classical base orders use matrices transcribed from a
  2026 data file of the math74 collection, although the matrices themselves predate 2026. Each one
  is checked exactly; see `m256/provenance/README.md`.

## License

Code: MIT (`LICENSE`). Paper and data: CC BY 4.0.
