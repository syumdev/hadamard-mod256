"""Find a weighing matrix W(n,w) (rows +-1 on w positions, orthogonal) by randomized DFS."""
import numpy as np, itertools as it, sys, json, time
n, w, seed = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]); rng = np.random.default_rng(seed)
rows = []
for S in it.combinations(range(n), w):
    for sg in it.product((1, -1), repeat=w - 1):
        r = np.zeros(n, int); r[list(S)] = (1,) + sg; rows.append(r)
R = np.array(rows); print('cands', len(R), flush=True); t0 = time.time()
def rec(ch, idx):
    if len(ch) == n: return ch
    if time.time() - t0 > 600: return None
    sel = idx[np.all(R[idx] @ R[ch].T == 0, axis=1)] if ch else idx
    if len(sel) < n - len(ch): return None
    for q in rng.permutation(sel)[:6]:
        r = rec(ch + [q], sel[sel != q])
        if r: return r
    return None
sol = rec([], np.arange(len(R)))
if sol:
    W = R[sol]; W = W * np.where(np.arange(n)[:, None] >= 0, 1, 1)
    print('found', np.array_equal(W @ W.T, w * np.eye(n, dtype=int))); json.dump(W.tolist(), open(f'W{n}_{w}.json', 'w'))
else: print('none')
