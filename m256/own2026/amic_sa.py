import numpy as np, sys, json, subprocess, os
EXE = os.environ.get('AMIC_EXE', './cpp/amic_sa')
t, x, y, seed = map(int, sys.argv[1:5]); iters = int(sys.argv[5]) if len(sys.argv) > 5 else 20000000
y0 = t - x - y
out = sys.argv[7] if len(sys.argv) > 7 else f'amicable_t{t}_x{x}_y{y}.json'
if len(sys.argv) > 6 and sys.argv[6] != '-':
    N = np.array(json.load(open(sys.argv[6])))
else:
    Hx = {1: np.array([[1]]), 2: np.array([[1, 1], [1, -1]]),
          4: np.array([[1, 1, 1, 1], [1, -1, 1, -1], [1, 1, -1, -1], [1, -1, -1, 1]])}[x]
    N = np.kron(np.eye(t // x, dtype=int), Hx)
inp = (f'{t} {y0} {seed} 12 {iters}' if EXE == './cpp/amic_dfs' else f'{t} {y0} {seed} {iters}') + '\n' + '\n'.join(' '.join(map(str, r)) for r in N) + '\n'
_unused = f'{t}\n' + '\n'.join(' '.join(map(str, r)) for r in N) + '\n'
p = subprocess.run([EXE], input=inp, capture_output=True, text=True)
if p.returncode: print('none', p.stderr[-300:]); sys.exit(1)
M = np.array([[int(v) for v in l.split()] for l in p.stdout.strip().split('\n')])
ok = np.array_equal(M @ M.T, (x + 4 * y) * np.eye(t, dtype=int)) and np.array_equal(M @ N.T, N @ M.T) and np.array_equal(N @ N.T, x * np.eye(t, dtype=int))
print('found', ok)
if ok: json.dump(dict(t=t, x=x, y=y, M=M.tolist(), N=N.tolist()), open(out, 'w'))
