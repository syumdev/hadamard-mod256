"""Assemble each certificate's full matrix, check it with mhcheck (C++ engine and mhcheck.py
--engine numpy; -m 256 -m 512 -m 0 --hist, rows and columns), append to results.jsonl.
The packed matrix lives in the scratchpad and is deleted after both checks."""
import json, sys, subprocess, os, hashlib, pathlib, time
from assemble import build, write_packed
HERE = pathlib.Path(__file__).resolve().parent
VER = HERE.parents[1] / 'verifier'
SCR = pathlib.Path(os.environ.get('SCR', '/tmp'))
def run(path, method):
    rec = json.load(open(path)); n = rec['n']
    groups = rec['groups_words'] if 'groups_words' in rec else [rec['words']]
    H = build(groups); assert H.shape == (n, n)
    pk = SCR / f'{n}.packed'; sha = write_packed(H, pk); del H
    out = {}
    for eng, cmd in [('cpp', [str(VER / 'build/mhcheck'), str(pk), '--packed', str(n), '-m', '256', '-m', '512', '-m', '0', '--hist',
                              '--json', str(SCR / f'{n}.cpp.json')]),
                     ('numpy', ['python3', str(VER / 'mhcheck.py'), str(pk), '--packed', str(n), '-m', '256', '-m', '512', '-m', '0',
                                '--engine', 'numpy', '--hist', '--json', str(SCR / f'{n}.numpy.json')])]:
        t0 = time.time(); p = subprocess.run(cmd, capture_output=True, text=True)
        out[eng] = dict(exit=p.returncode, seconds=round(time.time() - t0, 1), stdout=p.stdout[-3000:],
                        report=json.load(open(SCR / f'{n}.{eng}.json')))
    os.remove(pk)
    res = dict(n=n, method=method, certificate=path, packed_sha256=sha,
               group_sizes=[len(g[0]) for g in groups],
               cpp=out['cpp'], numpy=out['numpy'])
    with open(HERE / 'results.jsonl', 'a') as f: f.write(json.dumps(res) + '\n')
    for eng in ('cpp', 'numpy'):
        print(n, eng, out[eng]['stdout'].strip().splitlines()[-9:])
    return res
if __name__ == '__main__':
    method = sys.argv[1]
    for p in sys.argv[2:]: run(p, method)
