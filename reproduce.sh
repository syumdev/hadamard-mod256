#!/bin/sh
# Rebuild and check the witnesses that replace the 2026-dated inputs.
#
#   ./reproduce.sh          rebuild the 24 witnesses and check them against m256/replacement_manifest.json
#   ./reproduce.sh --check  also check every rebuilt matrix with mhcheck (C++ engine,
#                           mod 256, all row pairs and all column pairs)
#   ./reproduce.sh --lean   also build the Lean development and run the axiom audit
#                           (about 1-2 hours and 10 GB of disk; needs elan)
#
# Flags can be combined. Needs python3 with numpy, and a C++20 compiler for the checker.
# Rebuilt matrices go to build/witnesses/ (git-ignored), which is emptied first, so a
# witness that is not rebuilt in this run cannot be counted.
#
# The run fails if an expected order is missing, an unexpected witness is present, the
# number of witnesses is not 24, a sha256 differs from the manifest, a matrix fails mhcheck,
# or (with --lean) a theorem depends on an axiom outside the audited whitelist.
set -eu
ROOT="$(cd "$(dirname "$0")" && pwd)"
OUT="$ROOT/build/witnesses"
MANIFEST="$ROOT/m256/replacement_manifest.json"
CHECK=0; LEAN=0
for a in "$@"; do
  case "$a" in
    --check) CHECK=1 ;;
    --lean) LEAN=1 ;;
    *) echo "unknown option: $a" >&2; exit 2 ;;
  esac
done
fail() { echo "reproduce.sh: FAIL: $*" >&2; exit 1; }

rm -rf "$OUT"; mkdir -p "$OUT"

echo "== checker: build and unit tests"
make -C "$ROOT/verifier" build >/dev/null
(cd "$ROOT/verifier" && python3 tests/run_tests.py) || fail "checker unit tests"

echo "== own2026: 20 witnesses rebuilt from their recorded certificates"
sh "$ROOT/m256/own2026/reproduce.sh" || fail "own2026 rebuild"
for f in "$ROOT"/m256/own2026/wit/*.packed; do cp "$f" "$OUT/"; done

echo "== independent2026: 4 cyclotomic Goethals-Seidel witnesses"
(cd "$ROOT/m256/independent2026" && python3 - "$OUT" <<'PY'
import json, sys
from assemble import build, write_packed
out = sys.argv[1]; done = set()
for l in open('results.jsonl'):
    r = json.loads(l)
    if not r.get('certificate', '').startswith('gs_cyc_') or r['n'] in done: continue
    done.add(r['n']); rec = json.load(open(r['certificate']))
    groups = rec['groups_words'] if 'groups_words' in rec else [rec['words']]
    write_packed(build(groups), f"{out}/{r['n']}.packed")
    print(r['n'], 'built')
PY
) || fail "independent2026 rebuild"

echo "== manifest: orders, count and sha256"
python3 - "$OUT" "$MANIFEST" <<'PY' || fail "manifest check"
import json, sys, os, hashlib
out, manifest = sys.argv[1], json.load(open(sys.argv[2]))
want = {int(n): w['sha256'] for n, w in manifest['witnesses'].items()}
assert len(want) == manifest['count'] == 24, 'manifest is not a list of 24 orders'
files = [f for f in os.listdir(out)]
got = {int(f[:-len('.packed')]) for f in files if f.endswith('.packed')}
bad = 0
for f in files:
    if not f.endswith('.packed'): print('unexpected file', f); bad += 1
for n in sorted(want.keys() - got): print('missing', n); bad += 1
for n in sorted(got - want.keys()): print('unexpected', n); bad += 1
for n in sorted(want.keys() & got):
    h = hashlib.sha256(open(f'{out}/{n}.packed', 'rb').read()).hexdigest()
    if h != want[n]: print('sha256 mismatch', n); bad += 1
print(len(got), 'witnesses rebuilt,', len(want), 'expected')
if bad: print(bad, 'problems'); raise SystemExit(1)
print('all 24 witnesses present, none unexpected, all sha256 match the manifest')
PY

if [ "$CHECK" = 1 ]; then
  echo "== mhcheck mod 256, rows and columns"
  n_ok=0
  for n in $(python3 -c "import json,sys; print(' '.join(json.load(open(sys.argv[1]))['witnesses']))" "$MANIFEST"); do
    "$ROOT/verifier/build/mhcheck" "$OUT/$n.packed" --packed "$n" -m 256 >/dev/null \
      || fail "mhcheck rejects order $n"
    echo "$n PASS"; n_ok=$((n_ok + 1))
  done
  [ "$n_ok" -eq 24 ] || fail "mhcheck checked $n_ok witnesses, expected 24"
fi

if [ "$LEAN" = 1 ]; then
  echo "== Lean: build and axiom audit"
  (cd "$ROOT/lean" && lake exe cache get && lake build) || fail "lake build"
  (cd "$ROOT/lean" && python3 scripts/check_axioms.py) || fail "axiom audit"
fi
echo "reproduce.sh: all steps passed"
