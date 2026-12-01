#!/bin/sh
# Rebuild and check the witnesses that replace the 2026-dated inputs, without Lean.
#
#   ./reproduce.sh          rebuild the 24 witnesses and compare their sha256 with the records
#   ./reproduce.sh --check  also check every rebuilt matrix with mhcheck (C++ engine,
#                           mod 256, all row pairs and all column pairs)
#
# Needs python3 with numpy, and a C++20 compiler for the checker. The Lean proof is checked
# separately (see README.md). Rebuilt matrices go to build/witnesses/ (git-ignored).
set -e
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="$ROOT/build/witnesses"
mkdir -p "$OUT"

echo "== checker: build and unit tests"
make -C "$ROOT/verifier" build >/dev/null
(cd "$ROOT/verifier" && python3 tests/run_tests.py)

echo "== own2026: 20 witnesses rebuilt from their recorded certificates"
sh "$ROOT/m256/own2026/reproduce.sh"
for f in "$ROOT"/m256/own2026/wit/*.packed; do cp "$f" "$OUT/"; done

echo "== independent2026: 4 cyclotomic Goethals-Seidel witnesses"
(cd "$ROOT/m256/independent2026" && python3 - "$OUT" <<'PY'
import json, sys, hashlib
from assemble import build, write_packed
out = sys.argv[1]; bad = 0; seen = set()
for l in open('results.jsonl'):
    r = json.loads(l)
    if not r.get('certificate', '').startswith('gs_cyc_') or r['n'] in seen: continue
    seen.add(r['n']); rec = json.load(open(r['certificate']))
    groups = rec['groups_words'] if 'groups_words' in rec else [rec['words']]
    H = build(groups); p = f"{out}/{r['n']}.packed"; write_packed(H, p)
    got = hashlib.sha256(open(p, 'rb').read()).hexdigest()
    ok = got == r['packed_sha256']; bad += not ok
    print(r['n'], 'OK' if ok else 'MISMATCH')
print(len(seen) - bad, 'of', len(seen), 'witnesses match the recorded sha256')
raise SystemExit(bad)
PY
)

if [ "$1" = "--check" ]; then
  echo "== mhcheck mod 256, rows and columns"
  for f in "$OUT"/*.packed; do
    n=$(basename "$f" .packed)
    "$ROOT/verifier/build/mhcheck" "$f" --packed "$n" -m 256 >/dev/null
    echo "$n PASS"
  done
fi
echo "reproduce.sh: all steps passed"
