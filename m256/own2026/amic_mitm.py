import numpy as np, sys, json, subprocess
Nf, x, y, seed, out = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
BR = int(sys.argv[6]) if len(sys.argv) > 6 else 6; MAXN = int(sys.argv[7]) if len(sys.argv) > 7 else 3000
N = np.array(json.load(open(Nf))); t = len(N); y0 = t - x - y
inp = f'{t} {y0} {seed} {BR} {MAXN} 2000\n' + '\n'.join(' '.join(map(str, r)) for r in N) + '\n'
p = subprocess.run(['./cpp/amic_mitm'], input=inp, capture_output=True, text=True)
M = np.array([[int(v) for v in l.split()] for l in p.stdout.strip().split('\n')])
ok = np.array_equal(M @ M.T, (x + 4 * y) * np.eye(t, dtype=int)) and np.array_equal(M @ N.T, N @ M.T) and np.array_equal(N @ N.T, x * np.eye(t, dtype=int)) \
     and np.all((np.abs(M) == 1) == (N != 0)) and np.all((M == 0).sum(axis=1) == y0)
print('found', ok)
if ok: json.dump(dict(t=t, x=x, y=y, M=M.tolist(), N=N.tolist()), open(out, 'w'))
