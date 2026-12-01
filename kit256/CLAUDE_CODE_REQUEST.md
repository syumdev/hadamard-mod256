# Task for Claude Code: independent M256 verification, then Lean certification

Work in a new directory/branch of the existing Hadamard repository. Do not overwrite M128 witnesses, particularly `H2876.npy`, which passes 128 but fails 256. The uploaded M128 verifier is included verbatim under `verifier/`; `packed_check.cpp` is an additive adapter, not a replacement for the original arithmetic. Use the pinned existing Lean toolchain and the existing general M128 lemmas A–D if their statements match. Never silently assume the universal M128 theorem or an ordinary Hadamard conjecture. The M256 proof is independent of M128.

## Phase 0 — understand the proof and audit the checker

Read `UNIVERSAL256_PROOF.md`, `LEAN_PROOF_SPEC.md`, and `verifier/mhcheck.{cpp,py}`. Rebuild from source. `make -C verifier test` runs both normal and optimized Python test suites. To run `test-big`, place the original M128 witness in the expected sibling `kit/upstream/mod128_2876_explicit.npz` path (or adjust the test fixture path without modifying the data). Its failure at 256 is a mandatory negative regression test, not a failure of M256. The supplied historic logs are in `fresh_logs/`, separately from any new logs. Ensure all engines agree on histograms, counts and moduli. Add negative tests for the packed adapter: malformed size, extra bytes, invalid padding, exact matrix, single sign flip, orientation mismatch counterexample, and agreement against the original checker on small cases. The packed format encodes every entry as a sign by definition, so additionally verify all pre-encoding matrices/words have the correct alphabet; a nonbinary array must never be coerced by `H<0` without checking.

## Phase 1 — new M256 computational campaign

In a clean extracted package:

```sh
python -m pip install numpy sympy
python unpack_archives.py
python audit_ledger.py
python export_couplings.py --output reports/couplings.json
make -C verifier test
python verify_campaign.py --orders 2876 3004 5884 7388 7628 --threads 4 --original-max 8000 --reports reports/m256_smoke
python verify_campaign.py --threads 8 --original-max 6000 --reports reports/m256_full
```

Use an appropriate thread count and memory budget. Full campaign reconstructs 151 modular witnesses, including 24 initial and 127 later. `--python-max 3000` (or a higher safe threshold) additionally runs both Python engines and compares exact reports. The original checker materializes a dense signed integer matrix and is memory-heavy; at order 45k the packed adapter uses far less memory, invokes the same uploaded C++ `check_side` function, and independently forms the transpose of the actual packed rows. It checks all pairs, never samples. The adapter is a new input/transpose path, not an independent arithmetic implementation; cross-check it with the original and Python at feasible sizes. Full campaign can be expensive, so shard with `--orders` into unique report directories and merge by exact order set, source/digest and full-pass conditions. Never infer success from a timeout. Some upstream constructors use `assert`, so DO NOT use Python -O or PYTHONOPTIMIZE for them. Some seed-corner assembly is a deterministic bounded search over sign/permutation choices; no new target witness search is intended. Preserve original archives; record hashes and do not overwrite canonical certificates during replay.

Check the 852 classical input orders separately. Recover exact witnesses from known constructions, SageMath and/or published data, verify with the original checker or compact exact construction proofs. For each ordinary order verify exact Gram when feasible (original checker `-m 0`), otherwise prove the ingredient construction and record the dependency. Use `export_couplings.py --skew-dir <directory>` to supply the remaining exact skew matrices as `<b>.npy`. Also check every one of the 32 couplings and skewness, support, exact Gram. Verify all 32 residues by direct composition smoke tests and tensor doublings. These are useful regression tests but not the universal proof. Independently check the finite certificate ledger against the cited survey, including prime-power conditions and the Table 5 list. Produce separate ledgers for fully checked, theorem-supported but not reconstructed, failed, and unresolved inputs.

## Phase 2 — Lean

Follow `LEAN_PROOF_SPEC.md` in detail. Inspect existing Lean files; reuse definitions and already-proven general lemmas only after checking their actual statements, dependencies and axioms. `lean_starter/` is a convenience (uncompiled); adapt syntax to the pinned toolchain. Prove the general lemmas and finite data correspondence. Prefer reflection on compact words/correlations and group-circulant blocks, not huge explicit dense multiplication. Build a theorem for the reduction assuming finite base/coupling facts as explicit arguments first. Then discharge those facts with actual proofs; conditional and unconditional theorem names must be distinct. No fake verification via custom axioms, `sorry`, external report import, or asserting the desired result. Do not weaken the theorem statement to a finite range. Report unresolved obligations rather than hiding them.

## Deliverables

1. Clean `reports/` including checker tests, exact ledger, per-order JSON, certificate SHA-256, all errors and summary. Provide 151 modular results, 852 classical input statuses, 32 couplings, plus composition/tensor regression examples.
2. Lean source, lockfiles/toolchain, build log, final theorem declaration and `#print axioms` output; separate conditional and unconditional status. Provide a lemma-to-paper correspondence table and unresolved assumptions if any.
3. A short human audit: every mathematical dependency, whether it is proven in Lean or merely cited, and whether it was recomputed. State exactly whether M256 is computationally verified, conditionally formalized, or unconditionally Lean-certified. Do not call an incomplete proof complete.

The precise target is: for every positive natural L, a binary matrix of order 4L has row Gram congruent to 4L I modulo 256. If established, M128 follows by divisibility. It does not imply the full Hadamard conjecture.
