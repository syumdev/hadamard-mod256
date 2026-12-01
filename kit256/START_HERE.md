# M256 independent verification package

**Status:** consolidated candidate computer-assisted mathematical proof, not yet a fully independently replayed or Lean-certified theorem. The original proof and all historical certificate archives are preserved. The new tools adapt the exact verifier provided by the user.

Start with `CLAUDE_CODE_REQUEST.md`, then read `UNIVERSAL256_PROOF.md` and `LEAN_PROOF_SPEC.md`. Extract with `python unpack_archives.py` before running the new campaign. Python 3 + NumPy + SymPy and a C++20 compiler are required. Use the existing Lean toolchain for formalization.

## What was independently run in this session

- Recompiled the uploaded C++ verifier on the current Linux host (the uploaded binary itself is macOS ARM64). Its supplied unit tests passed under normal Python and `python -O` (not the optional big fixture, which was not supplied).
- Replayed `audit_ledger.py`: 32 residue rows, 1,003 finite base orders, 852 classical existence inputs, 24 initial modular witnesses, 127 later modular witnesses, zero missing indices. This is set/arithmetic verification, not verification of all witnesses.
- Exported and exactly checked 25 of 32 coupling matrices. Seven remaining residue rows require ordinary skew matrices from published existence results: (a,b)=(4,172),(20,28),(100,76),(180,124),(188,116),(236,196),(252,52). See `fresh_logs/couplings.json`.
- Reconstructed and fully pair-checked at modulus 256, in both orientations, 15 explicit modular witnesses: 2396, 2876, 3004, 3788, 3820, 4076, 4348, 4676, 5884, 6332, 6652, 6876, 7388, 7628, 8396. See fresh JSON and logs. Several other witness constructors also completed, but their direct pair checks were interrupted and are not counted as passes. A full 151-witness campaign is still required. The original unmodified C++ checker and packed adapter were cross-checked on the new 2876 witness and agreed exactly; row and column gcds are both 256, with 4,134,250 distinct pairs per side.
- The packed adapter reuses the existing checker arithmetic and forms the transpose of the actual row data. This is not a wholly independent third arithmetic algorithm. It is intended to avoid dense int64 allocations at large orders. The original Python engines should be cross-checked at feasible sizes.
- The 852 published ordinary existence inputs and seven remaining couplings were not reconstructed here. The historical survey's construction rules and Table 5 list were consulted, but an order-by-order independent proof/certificate audit remains necessary.
- Lean is not installed in this environment. `lean_starter` contains uncompiled source candidates and literal ledger data, not a verified final theorem. Claude Code must implement and check all formal obligations in `LEAN_PROOF_SPEC.md`.

## Files

- `UNIVERSAL256_PROOF.md`: full human-readable mathematical argument and finite certificate references.
- `archives/`: immutable source certificates from earlier rounds, including classical ingredients; `unpack_archives.py` extracts them.
- `audit_ledger.py`, `induction_ledger.csv`, `base_certificate_index.csv`, `exception_certificate_index.csv`: exact finite reduction and index data.
- `replay_local.py`: original local certificate replay.
- `verifier/`: supplied source and tests, plus `packed_check.cpp`.
- `build_witness.py`, `verify_campaign.py`, `export_couplings.py`: new explicit witness construction, direct pair-check campaign, and coupling export. Some constructor paths have not been independently exercised at all orders; repair/report failures rather than assuming success. `build_witness.py` contains a streaming GS assembler for large group-developed certificates.
- `lean_starter/`, `LEAN_PROOF_SPEC.md`: definitions, induction starters, exact proof obligations, and soundness/axiom audit criteria.
- `audit_logs/`: historical proof-package logs (not fresh checks).
- `fresh_logs/`: fresh ledger/checker/smoke logs and uploaded M128 regression records; distinguish reports marked pass from logs with only construction completion.

The final target is `∀ L : ℕ, 0 < L → MH 256 (4*L)`. No claim of the universal arbitrary-modulus Hadamard theorem follows from this fixed modulus result.
