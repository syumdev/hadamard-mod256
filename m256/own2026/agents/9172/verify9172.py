"""Second-engine verification of every own2026 witness: mhcheck C++ and numpy engines, both
orientations, -m 256 -m 512 -m 0 --hist; reports must agree; records to results.jsonl."""
import json, subprocess, sys, hashlib, time, pathlib
VER = pathlib.Path(__file__).resolve().parents[4] / 'verifier'
def sha(p):
    h = hashlib.sha256(); h.update(open(p, 'rb').read()); return h.hexdigest()
def strip(r): return {k: v for k, v in r.items() if k not in ('engine', 'file')}
out = open('agents/9172/results.json', 'a')
for n in [int(x) for x in sys.argv[1:]]:
    pk = f'wit/{n}.packed'; rec = dict(order=n, sha256_packed_rows=sha(pk), status='FAIL')
    reps = {}
    for eng in ('cpp', 'numpy'):
        j = f'agents/9172/{n}.{eng}.full.json'
        cmd = ([str(VER / 'build' / 'mhcheck'), pk, '--packed', str(n)] if eng == 'cpp' else
               [sys.executable, str(VER / 'mhcheck.py'), pk, '--packed', str(n), '--engine', 'numpy'])
        cmd += ['-m', '256', '-m', '512', '-m', '0', '--hist', '--json', j]
        t0 = time.time(); p = subprocess.run(cmd, capture_output=True, text=True)
        open(f'agents/9172/{n}.{eng}.full.log', 'w').write(p.stdout + p.stderr)
        reps[eng] = json.load(open(j)); rec[f'{eng}_seconds'] = round(time.time() - t0, 1)
    c, q = reps['cpp'], reps['numpy']
    rec['engines_agree'] = strip(c) == strip(q)
    for side in ('rows', 'columns'):
        s = c[side]; rec[f'{side}_pairs'] = s['pairs']; rec[f'{side}_gcd'] = s['gcd']
        rec[f'{side}_pass256'] = s['moduli']['256']['pass']
    rec['pairs_expected'] = n * (n - 1) // 2
    ok = rec['engines_agree'] and rec['rows_pass256'] and rec['columns_pass256'] and rec['rows_pairs'] == rec['pairs_expected'] == rec['columns_pairs']
    rec['status'] = 'PASS' if ok else 'FAIL'
    out.write(json.dumps(rec) + '\n'); out.flush()
    print(n, rec['status'], rec['rows_gcd'], rec['columns_gcd'], rec['engines_agree'], rec['cpp_seconds'], rec['numpy_seconds'], flush=True)
