"""Amicable pair with M = E N + 2 Z (E = diag signs): Z has y entries +-1 on the zero positions of N
(y0 zeros left).  Exhaustive DFS over rows.  Usage: amic_restricted.py Nfile x y out.json"""
import numpy as np, itertools as it, sys, json, time
N = np.array(json.load(open(sys.argv[1]))); x, y = int(sys.argv[2]), int(sys.argv[3]); out = sys.argv[4]
t = len(N); y0 = t - x - y
cands = []
for i in range(t):
    zpos = [k for k in range(t) if N[i, k] == 0]
    rows = []
    for Y in it.combinations(zpos, y):
        for sg in it.product((1, -1), repeat=y):
            for e in (1, -1):
                m = e * N[i].copy(); m[list(Y)] = 2 * np.array(sg); rows.append(m)
    cands.append(np.array(rows))
print('per-row', [len(c) for c in cands][:3], flush=True)
sol = None; t0 = time.time(); nodes = [0]
order = sorted(range(t), key=lambda i: len(cands[i]))
def rec(k, chosen):
    global sol
    nodes[0] += 1
    if k == t: sol = dict(chosen); return True
    i = order[k]; C = cands[i]; mask = np.ones(len(C), bool)
    for j, mj in chosen.items():
        mask &= (C @ mj == 0) & (C @ N[j] == N[i] @ mj)
    for q in np.flatnonzero(mask):
        chosen[i] = C[q]
        if rec(k + 1, chosen): return True
        del chosen[i]
    return False
rec(0, {})
print('nodes', nodes[0], 'time', round(time.time() - t0, 1))
if sol:
    M = np.array([sol[i] for i in range(t)])
    ok = np.array_equal(M @ M.T, (x + 4 * y) * np.eye(t, dtype=int)) and np.array_equal(M @ N.T, N @ M.T)
    print('found', ok); json.dump(dict(t=t, x=x, y=y, M=M.tolist(), N=N.tolist()), open(out, 'w'))
else: print('none (exhaustive within restricted family)')
