#!/bin/sh
# Rebuild every own2026 witness from its recorded certificate data (no searches are rerun)
# and compare the sha256 of each packed matrix with results.jsonl.
# Run from anywhere; needs python3 with numpy. Takes a few minutes.
set -e
cd "$(dirname "$0")"
mkdir -p wit
# start empty, so that a witness not rebuilt in this run cannot be counted
rm -f wit/*.packed
# dyadic, amicable and lexicographic inflations (this directory)
for n in 2092 3732 4532 7828; do python3 build_dyadic.py spec_$n.json wit/$n.packed; done
python3 build_amicable.py amicable_t8_x2_y5.json I 107 1132 wit/1132.packed
python3 build_amicable.py amicable_t8_x2_y5.json II 181 1388 wit/1388.packed
python3 build_amicable.py amicable_t8_x2_y3.json I 1123 2148 wit/2148.packed
# The 12x12 corner search is randomized; rebuild from the recorded corner.
CORNER_FROM=corner_1916.json python3 build_amicable.py amicable_t12_x2_y9.json I 379 1916 wit/1916.packed
python3 build_lex.py 27 19 conf6 I 2659 5732 wit/5732.packed
python3 build_lex.py 19 27 conf10x2 I 251 10492 wit/10492.packed
# per-order constructions (agents/<n>/REPORT.md describes each one and the search that found it)
python3 agents/716/build716.py
python3 agents/2636/build2636.py
for n in 2284 2292 2884 3460 4844 6644; do python3 agents/$n/build$n.py wit/$n.packed; done
CORNER_FROM=agents/6108/corner_6108.json python3 build_amicable.py agents/6108/amicable_t32_x4_y11.json I 2011 6108 wit/6108.packed
CORNER_FROM=agents/9172/corner_9172.json python3 agents/9172/build9172.py agents/9172/pair_t14.json wit/9172.packed
python3 - <<'PY'
import json, hashlib
want = {}
for l in open('results.jsonl'):
    r = json.loads(l); want[r['order']] = r['sha256_packed_rows']
bad = 0
for n, h in sorted(want.items()):
    got = hashlib.sha256(open(f'wit/{n}.packed', 'rb').read()).hexdigest()
    print(n, 'OK' if got == h else 'MISMATCH'); bad += got != h
print(len(want) - bad, 'of', len(want), 'witnesses match the recorded sha256')
raise SystemExit(bad)
PY
