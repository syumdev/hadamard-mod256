"""verify_all.py logic for n=716, results to agents/716/results.json."""
import json, subprocess, sys, hashlib, time, pathlib
ROOT = pathlib.Path(__file__).resolve().parents[2]
VER = ROOT.parents[1] / 'verifier'
def sha(p): return hashlib.sha256(open(p, 'rb').read()).hexdigest()
def strip(r): return {k: v for k, v in r.items() if k not in ('engine', 'file')}
n = 716; pk = str(ROOT / f'wit/{n}.packed'); rec = dict(order=n, sha256_packed_rows=sha(pk), status='FAIL'); reps = {}
for eng in ('cpp', 'numpy'):
    j = str(ROOT / f'wit/{n}.{eng}.full.json')
    cmd = ([str(VER / 'build' / 'mhcheck'), pk, '--packed', str(n)] if eng == 'cpp' else
           [sys.executable, str(VER / 'mhcheck.py'), pk, '--packed', str(n), '--engine', 'numpy'])
    cmd += ['-m', '256', '-m', '512', '-m', '0', '--hist', '--json', j]
    t0 = time.time(); p = subprocess.run(cmd, capture_output=True, text=True)
    open(str(ROOT / f'wit/{n}.{eng}.full.log'), 'w').write(p.stdout + p.stderr)
    reps[eng] = json.load(open(j)); rec[f'{eng}_seconds'] = round(time.time() - t0, 1); rec[f'{eng}_exit'] = p.returncode
c, q = reps['cpp'], reps['numpy']
rec['engines_agree'] = strip(c) == strip(q)
for side in ('rows', 'columns'):
    s = c[side]; rec[f'{side}_pairs'] = s['pairs']; rec[f'{side}_gcd'] = s['gcd']; rec[f'{side}_pass256'] = s['moduli']['256']['pass']
rec['pairs_expected'] = n * (n - 1) // 2
ok = rec['engines_agree'] and rec['rows_pass256'] and rec['columns_pass256'] and rec['rows_pairs'] == rec['pairs_expected'] == rec['columns_pairs']
rec['status'] = 'PASS' if ok else 'FAIL'
json.dump(rec, open(pathlib.Path(__file__).parent / 'results.json', 'w'), indent=1); print(json.dumps(rec))
