# Fresh-clone verification

Clone of an earlier revision of this repository with byte-identical .lean sources (later edits only scrubbed local paths from logs and reports) into an empty directory; 'lake exe cache get', then 'lake build', then 'python3 scripts/check_axioms.py'.
Machine: Apple Silicon (arm64) macOS, 10 cores. Lean 4.37.0-rc1.

```
Sat Nov 28 03:14:23 KST 2026
Sat Nov 28 03:15:49 KST 2026
Build completed successfully (7958 jobs).
lake build  21883.02s user 2359.82s system 618% cpu 1:05:19.95 total
build_rc=0
audit_rc=0
Sat Nov 28 04:21:26 KST 2026
OK  Hadamard256.universal256_two: std=['Classical.choice', 'Quot.sound', 'propext'] native=783
TWO-SIDED AXIOM AUDIT PASS
OK  Hadamard256.universal256: std=['Classical.choice', 'Quot.sound', 'propext'] native=755
Hadamard256.Ind.universal256_ind_of: 833 axioms, 130 from Ind witnesses, forbidden hits 0, unknown 0; conditional on missingOrders = [668]
AXIOM AUDIT (row-only and independent) PASS
AXIOM AUDIT PASS
```

## Second run (1 December 2026)

Fresh clone of the cleaned-up publication repository (same .lean sources), same machine and procedure.

```
Tue Dec  1 15:41:02 KST 2026
Build completed successfully (7958 jobs).
lake build  22623.30s user 5484.93s system 385% cpu 2:01:33.07 total
build_rc=0
TWO-SIDED AXIOM AUDIT PASS
AXIOM AUDIT (row-only and independent) PASS
AXIOM AUDIT PASS
audit_rc=0
Tue Dec  1 17:43:20 KST 2026
```
