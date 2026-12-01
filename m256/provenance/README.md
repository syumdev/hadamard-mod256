# Provenance of the M256 proof's ingredients, and the T(109)-free theorem

Status (2026-11-27): `Hadamard256.universal256_no2026T` is proved in `../../lean` without
T(109) or the other 2026 ingredients listed under "Replaced" below. Sixteen non-nine orders still rest on
a 2026 ingredient in that theorem; they are listed under "Not replaced", each with the reason.

## 1. Audit (`provenance.py` → `provenance.csv`, `provenance_summary.json`)

For each of the 1003 base orders (`../reports/base_orders_status.csv`) the CSV lists the ingredients of
- the Lean discharge in `../../lean` (`Hadamard256.universal256`), and
- the computational matrix that mhcheck verified, where it differs from the Lean data. Examples: Miyamoto
  orders, whose Lean proof uses an exact input of order q−1 while the checked matrix is the math74 PNG, and
  Cooper–Wallis orders whose checked matrix is a PNG.

Columns: `order, ingredient, source, date, used_in_lean, role, flag`.

**Dating sources.** Dates come only from the files at hand:
- `independent_audit/reports/archive/arxiv_2610.27175v2.txt` (Egan et al., Oct 2026): §1, §4 and Tables 3–5.
  It lists every order ≤ 10000 settled in 2026 and dates the 2026 repositories: Kumar commit 2d45dbb of
  18 Oct 2026; Jones Hadamard-T v0.1.0 of 29 Aug 2026; Schumer Zenodo of 17 Sep 2026; Cooley, Oct 2026;
  AVRH announcement of 12 Aug 2026.
- Kumar's README in `../classical/ingredients/kumar_d885022/`.
- Sage docstrings in passagemath 10.8.14: `[CRSKKY1989]`, `[KTR2005]`, `[BDKR2013]`, `[Lon2013]` and
  Sawade 1985.
- The kit READMEs (`../work/r1`, dated 26 Nov 2026).

One web fetch was made, of https://www.math74.com/Hadamard/notation.html, to read the recipe notation. The
page carries no dates.

**Flags.**

| flag | meaning | orders |
|---|---|---:|
| `2026-ingredient` | an input object first published in 2026 or later | 24 (non-nine) |
| `nine-2026` | the nine AVRH orders (out of scope) | 9 |
| `2026-route` | order first reached in 2026 (Kumar, Paley blocks) by combining pre-2026 results; every ingredient pre-2026 | 44 |
| `2026-data-only` | classical object (recipe and order pre-2026); only the math74 data file is from 2026 | 233 |
| `internal` | produced by the M256 kit or this project (modular GS words, L3 words, couplings) | 151 + ALL |
| `none` | pure or pre-2026 published data | rest |

**Lean-side sources (orders whose discharge uses the source):**

| source | orders |
|---|---:|
| Paley I/II (1933) | 506 |
| math74 PNG archive (2026-10) | 233 |
| kit-internal words | 152 |
| Sage data (T-sequences, Williamson-type) | 141 |
| Turyn WT from the Paley conference matrix (1972) | 82 |
| Kumar repo d885022 | 7 |

The Lean T-files `CW/T/*` match Sage `T_sequences_smallcases` (31, 71 and others checked byte for byte),
except for:
- T67, which is Sage's db[67] (Sawade 1985);
- T109, which is Kumar's T(109) (2026);
- T163, which is Jones's T(163) (2026).

Turyn and Paley inputs are built from scratch, in `cw.py` and in Lean (`CW/Turyn.lean`, `Paley/`). They carry
no data.

**Every non-nine order with a 2026 ingredient in its lean discharge (24):**

| order | 2026 ingredient | date | lean discharge |
|---:|---|---|---|
| 13516 | T(109), Kumar ("New") | 2026 | CW O13516 |
| 17876 | T(109) via Paley blocks | 2026 | ClassicalGS C17876 |
| 30956 | T(109) via Paley blocks | 2026 | ClassicalGS C30956 |
| 14996 | T(163), Jones | 2026-08-29 | CW O14996 |
| 36844 | T(151), Schumer | 2026-09-17 | ClassicalGS C36844 |
| 10492 | T(43) instance from a Kumar search; T(43) existence: Seberry–Yamada 1992 | 2026 (instance) | ClassicalGS C10492 |
| 12220 | WT(47), Kumar, bordered over Z_46; first listed in arXiv:2605.08661 | 2026 | CW O12220 |
| 2884, 4532, 7828 | math74 G(TM(103),W(·)); T(103) Jones/Schneider | 2026-08-29 | ClassicalGS |
| 6644 | math74 G(TM(151),W(11)) | 2026-09-17 | ClassicalGS |
| 2092, 2292 | math74 B(n,1), Cooley | 2026-10 | L4 |
| 2148, 2636 | math74 B(n,3), Kumar | 2026 | L4 dense |
| 2284 | math74 A(571), Kumar | 2026 | ClassicalGS |
| 3732 | math74 A(933), Egan et al. | 2026-10 | ClassicalGS |
| 3460, 4844, 7612 | WT(173) from the symmetric BH(86,4) of Egan et al. | 2026-10 | CW (math74 blocks) |
| 6108, 9708 | Kumar Miyamoto blocks (survey Remark 8) | 2026 | Dense |
| 5732 | Miyamoto I input H(1432) = 2·H(716), a nine order | 2026-08-12 | L5 |
| 9172 | Miyamoto I input H(2292), Cooley | 2026-10 | L5 |

## 2. Replacements

Every matrix was judged only by `verifier/build/mhcheck` (C++, `--threads 4`) and
`verifier/mhcheck.py --engine numpy`:
- `-m 0` for exact matrices, `-m 256` for modular ones;
- rows and columns, all pairs.

Results are in `replacements.json` and `reports/`. The builders are `cw_prov.py` (route a) and
`build_infl.py` (route b). Packed matrices were deleted after checking; the sha256 values are those of the
checked files.

| order | route | ingredients (dates) | sha256 (packed rows) | mhcheck |
|---:|---|---|---|---|
| 13516 | (a) Cooper–Wallis T(31) × WT(109) | T(31) Sage (≤2013); WT(109) Miyamoto II (1991) from the Paley conference matrix C(54), q = 53 (1933) | 09cb88ea…2516 | exact, 91,334,370 pairs, both engines |
| 17876 | (a) Cooper–Wallis T(41) × WT(109) | T(41) Sage (≤2013); WT(109) as above | 444973323e…d437 | exact, 159,766,750 pairs, both engines |
| 30956 | (a) Cooper–Wallis T(71) × WT(109) | T(71) Sage (≤2013); WT(109) as above | 8f5706ec…76b0 | exact, 479,121,490 pairs, both engines |
| 12220 | (b) rank-4, Z_11×Z_163, r 188, seed Paley I 5052 (q 5051) | kit L3 words (existing Lean file); Paley | bcc93ec3…3998 | mod 256, gcd 256, 74,658,090 pairs |
| 14996 | (b) rank-4, Z_13×Z_197, r 148, seed Paley II 4756 (q 2377) | kit catalog words (new Lean file); Paley | d19bddbf…36fc | mod 256, 112,432,510 pairs |
| 36844 | (b) rank-4, Z_31×Z_223, r 236, seed Paley II 9196 (q 4597) | kit catalog words (new Lean file); Paley | 8dd8420d…126c | mod 256, 678,721,746 pairs |
| 7612 | (b) rank-4, Z_11×Z_163, r 188, seed Paley I 444 | kit L3 words; Paley | 22284f54…21d4 | mod 256, 28,967,466 pairs |
| 9708 | (b) rank-4, Z_11×Z_163, r 236, seed Paley I 2540 | kit L3 words; Paley | 0ee52444…ccd4 | mod 256, 47,117,778 pairs |
| 13516 (alt.) | (b) rank-4, Z_7×Z_439, r 204, seed Paley II 1228 (q 613) | kit L3 words; Paley | 61333b7c…801b | mod 256, gcd 768 |
| 30956 (alt.) | (b) rank-4, Z_47×Z_79, r 236, seed Paley II 16108 (q 8053) | kit L3 words; Paley | 6a684c36…ae00 | mod 256, gcd 256 |

**Caveat on WT(109).** The object predates 2026: it is Miyamoto II (1991) applied to the symmetric Paley
conference matrix of order 54, recipe `M2(C(53))`, and order 3052 = 4·7·109 is not among the 2026-settled
orders. However, the four 109×109 matrices are the ones lean already uses in `CW/O/O3052.lean`, which were
decoded from the math74 PNG 3052. That data file is from 2026 (`2026-data-only`). I did not rebuild
Miyamoto II from scratch.

The fully data-free alternatives `mh13516_infl` and `mh30956_infl` use only kit words and Paley seeds. They
are proved and checked, but `universal256_no2026T` uses route (a) for 13516 and 30956.

## 3. Not replaced (16 orders), and why

| order | residue mod 256 | reason |
|---:|---:|---|
| 2092, 2148, 2284, 2292, 2636, 3460, 3732, 4844, 6644, 9172 | 44, 100, 236, 244, 76, 132, 148, 236, 244, 212 | Open before 2026 (survey §1, §4), so there is no route (a). Route (b): no rank-2/4 cyclotomic word system of the right residue with \|G\| small enough. `search4.py` searched exhaustively over Z_a×Z_b, cells e ∈ {2,3,4,6}, ≤ 20 cells, for every \|G\| = 1 mod 128 with a Paley seed; `atlas.jsonl` covers p ≤ 7300. |
| 6108 | 220 | Open before 2026 (survey Remark 8). Route (b) found nothing, as above. |
| 5732 | 100 | Lean input 2·H(716) is a nine order. No (b) system found. A pre-2026 H(5732) is not established from the sources at hand. |
| 2884, 4532, 7828 | 68, 180, 148 | math74 uses TM(103) (2026). The orders are not in the survey's 2026 list, so some older construction exists, but the sources at hand do not name it. No (b) system found. |
| 10492 | 252 | T(43) exists classically (Seberry–Yamada 1992), but no pre-2026 instance is at hand: Sage has neither T(43), T(61) nor BS(22,21). No (b) system found. |

## Files

- Audit: `provenance.py`, `provenance.csv`, `provenance_summary.json`, `coverage_catalog.py`.
- Word systems: `wordsearch.py`, `search4.py` (exhaustive cyclotomic search), `atlas.py`/`run_atlas.py`
  (reachable residues per family), `target_search2.py` and logs `ts2_*.log`, `gsdirect.py`, `tmod.py`
  (negative experiments: direct mod-256 GS words; T(109) mod 64).
- Matrices: `build_infl.py`, `cw_prov.py`, `check_one.sh`, `check_cw.sh`, `specs/`, `reports/`,
  `replacements.json`.
- Lean: `gen_prov.py` writes `../../lean/Prov/{Repl,Keep,Alt}.lean` and `Prov/W/*.lean`. Hand-written:
  `Prov/Main.lean` and `Prov/CW/T41.lean`, generated once from Sage `T41.json`.

## 4. Lean (`../../lean`, an APFS clone of `lean`; `lean` and `lean` untouched)

```lean
theorem Hadamard256.universal256_no2026T : ∀ L : ℕ, 0 < L → MHExists 256 (4 * L)
```

`Prov/Main.lean` mirrors the dispatch chain of `universal256`, in this order:
1. the 8 orders in `Prov.replOrders` go to `Prov.mh_repl` (`Prov/Repl.lean`);
2. the classical-track dispatchers are re-listed case by case in `Prov/Keep.lean`. A replaced order is
   refuted from `n ∉ replOrders`, so its old certificate is never referenced;
3. GS words, Paley and L3 are used unchanged.

The nine orders keep their lean proofs. `Prov/Alt.lean` holds the route-(b) alternatives
`mh13516_infl` and `mh30956_infl`.

**Build.** `lake build Prov` succeeds; see `lean/logs/prov_build4.log`. There is one linter warning,
an unused simp lemma. New native checks:
- `Prov.W.P31_223_236_t4`: 1035 s;
- `Prov.W.P13_197_148_t4`: 221 s;
- `Prov.CW.T41`: 74 s.

**Axioms.** `python3 scripts/check_axioms.py` passes (`AXIOM AUDIT PASS`, `logs/check_axioms_prov.log`); the
`#print axioms` output is saved in `print_axioms_universal256_no2026T.txt`.
- `universal256_no2026T` has 741 native axioms, plus `propext`, `Classical.choice` and `Quot.sound`.
- By source: L3 201, L4 22, L5 21, L6 181, dense 1, Prov 8, couplings 1, modular GS 97, classical GS 209.
- None of these is T(109)-derived. The excluded names, enforced by the script, are:
  - `Hadamard256CW.T109.corr`, `Hadamard256CW.T109.oh`;
  - `Hadamard256CW.O13516.{pm,amic,sum}`;
  - `Hadamard256.ClassicalGS.check17876`, `Hadamard256.ClassicalGS.check30956`.
- The script also excludes the old certificates of the other replaced orders:
  - `ClassicalGS.check36844`, `Dense.checkX9708`;
  - `CW.O12220.*`, `CW.O14996.*`, `CW.T163.*`, `CW.O7612.*`.
- As a positive control, the script confirms that the old `universal256` does use all seven T(109) names.
