#!/usr/bin/env python3
"""Export group-circulant patch witnesses with exact Paley seeds for Lean (cpatch_step):
dyadic 3004/5308, octonion 10236/10748/11516/14316, R10 20428, R12 7628, and the dyadic chain steps.
Kit code runs only in the copy infl_export/work.  Output cp_<N>.json with:
  N, s, seed [type, q], t, p, group spec, A (t x t), corner rows/cols (kit indices) and signs,
  k[i][j] words over G ('+'/'-', indexed by the group encoding) with K((i,x),(j,y)) = k_ij(x - y),
  L (integer matrix with sum k_ij - A_ij = 128 L_ij).  Everything is re-checked in Lean."""
import json, os, sys, itertools
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__)); W = os.path.join(HERE, 'work')
sys.path.insert(0, os.path.join(W, 'r6'))
os.chdir(os.path.join(W, 'r6'))
import verify as r6v
from dyadic_verify import patch as dyadic_patch, skew

def corner_indices(H, A):
    """Replica of r6/verify.seed_corner returning (rows, rs, cols, cs) instead of the matrix."""
    t = len(A); n = len(H)
    for rs in itertools.product([1, -1], repeat=t - 1):
        signs = np.array((1, *rs), dtype=np.int64); rows = H[:t].astype(np.int64) * signs[:, None]; norm = rows * rows[0]; cols = []
        for j in range(t):
            tgt = A[:, j] * A[0, j]; hits = np.flatnonzero(np.all(norm == tgt[:, None], axis=0))
            if not len(hits): break
            cols.append(int(hits[0]))
        if len(cols) == t and len(set(cols)) == t:
            cs = [int(H[0, c] * A[0, l]) for l, c in enumerate(cols)]
            return list(range(t)), [int(x) for x in signs], cols, cs
    raise RuntimeError('no corner')

def group_spec(a, b):
    def one(q):
        if q in (9, 25, 27): 
            pr = round(q ** (1 / (2 if q in (9, 25) else 3))); return {'prime': pr, 'dim': 2 if q in (9, 25) else 3}
        return {'prime': q, 'dim': 1}
    return {'kind': 'prod', 'a': a, 'b': b, 'A': one(a), 'B': one(b)}

def words_from_Kbig(K, t, p):
    """k_ij(g) = K[(i,g),(j,0)] (column 0 of each block)."""
    return [[''.join('+' if K[i * p + g, j * p] == 1 else '-' for g in range(p)) for j in range(t)] for i in range(t)]

def check_circulant(K, t, p, diff):
    """K must be group-developed: K[(i,x),(j,y)] = K[(i, x-y), (j, 0)] for the kit group difference."""
    for i in range(t):
        for j in range(t):
            blk = K[i * p:(i + 1) * p, j * p:(j + 1) * p]
            col0 = blk[:, 0]
            # diff[y, x] = encoding of x - y in the kit tables (diff[i,j] = j - i)
            if not np.array_equal(blk, col0[diff.T]): raise RuntimeError(f'block {i},{j} not group-developed')

def finish(N, s, seed, t, p, G, A, rows, rs, cols, cs, words, out):
    H = r6v.paley(s, *seed).astype(np.int64)
    Ac = np.array([[rs[k] * H[rows[k], cols[l]] * cs[l] for l in range(t)] for k in range(t)])
    if not np.array_equal(Ac, A): raise RuntimeError(f'{N}: corner mismatch')
    ksum = np.array([[sum(1 if c == '+' else -1 for c in words[i][j]) for j in range(t)] for i in range(t)])
    D = ksum - A
    if np.any(D % 128): raise RuntimeError(f'{N}: row sums not 128-congruent')
    L = D // 128
    if np.any(L.sum(1) % 2): raise RuntimeError(f'{N}: odd L row sum')
    rec = dict(N=N, s=s, seed=seed, t=t, p=p, group=G, A=A.tolist(), rows=rows, rs=rs, cols=cols, cs=cs, k=words, L=L.tolist())
    json.dump(rec, open(os.path.join(HERE, f'cp_{N}.json'), 'w'))
    print('exported', N, 'seed', seed, 't', t, 'p', p, flush=True)

def kit_diff(a, b):
    da, ca, ra = r6v.group(a); db, cb, rb = r6v.group(b)
    return (da[:, None, :, None] * b + db[None, :, None, :]).reshape(a * b, a * b)

targets = set(map(int, sys.argv[1:])) if __name__ == "__main__" else {-1}
# dyadic
dy = json.load(open('dyadic_verified.json'))
for n, rec in dy.items():
    n = int(n)
    if targets and n not in targets: continue
    t, p = rec['t'], rec['p']; A = skew(t).astype(np.int64)
    H = r6v.paley(rec['s'], *rec['seed']); rows, rs, cols, cs = corner_indices(H, A)
    K = dyadic_patch(rec, True).astype(np.int64); check_circulant(K, t, p, kit_diff(rec['a'], rec['b']))
    finish(n, rec['s'], rec['seed'], t, p, group_spec(rec['a'], rec['b']), A, rows, rs, cols, cs, words_from_Kbig(K, t, p), None)
# octonion
os.chdir(os.path.join(W, 'r7')); sys.path.insert(0, os.path.join(W, 'r7'))
import oct_verify as ov
oc = json.load(open('oct_verified.json'))
for n, r in oc.items():
    n = int(n)
    if targets and n not in targets: continue
    s, t, p, a, b = r['s'], r['t'], r['p'], r['a'], r['b']
    da, ca, ra = r6v.group(a); db, cb, rb = r6v.group(b); cat = (3 * ca[:, None] + cb).ravel()
    Wd = np.array([1 - 2 * ((m >> cat) & 1) for m in r['masks']], dtype=np.int64)
    E, A = ov.coeff(t); A = A.astype(np.int64)
    idx = (da[:, None, :, None] * b + db[None, :, None, :]).reshape(p, p)
    K = sum(np.kron(e.astype(np.int64), w[idx]) for e, w in zip(E, Wd)); check_circulant(K, t, p, idx)
    H = r6v.paley(s, *r['seed']); rows, rs, cols, cs = corner_indices(H, A)
    finish(n, s, r['seed'], t, p, group_spec(a, b), A, rows, rs, cols, cs, words_from_Kbig(K, t, p), None)

def cyc_words(K, t, p):
    """K[g, i, j] with block(i,j)(x, y) = K[(y - x) % p, i, j]; Lean k_ij(g) = K[(-g) % p, i, j]."""
    return [[''.join('+' if K[(-g) % p, i, j] == 1 else '-' for g in range(p)) for j in range(t)] for i in range(t)]

# R10: 20428 (weighted arbitrary-corner binary inflation, cyclic Z_1153)
if not targets or 20428 in targets:
    os.chdir(os.path.join(W, 'r10')); sys.path.insert(0, os.path.join(W, 'r10'))
    import verify_direct_weighted as dw
    rec = json.load(open('direct_20428.json'))
    N, s, p, t = rec['N'], rec['s'], rec['p'], rec['t']
    F, Wd = dw.factors(rec); H = r6v.paley(s, 'II', s // 2 - 1).astype(np.int64)
    rows, cols, rs, cs = rec['rows'], rec['cols'], rec['row_signs'], rec['col_signs']
    A = np.array([[rs[k] * H[rows[k], cols[l]] * cs[l] for l in range(t)] for k in range(t)])
    K = np.einsum('g,ij->gij', np.ones(p, dtype=np.int64), A)
    for f, w in zip(F, Wd):
        i, j = np.nonzero(f); K[:, i, j] = w[:, None] * f[i, j]
    finish(N, s, ['II', s // 2 - 1], t, p, {'kind': 'cyclic', 'p': p}, A, rows, rs, cols, cs, cyc_words(K, t, p), None)

# R12: 7628 (amicable inflation, cyclic Z_129)
if not targets or 7628 in targets:
    D12 = os.path.join(W, 'r12', 'mod256_round12'); os.chdir(D12); sys.path.insert(0, D12)
    z = json.load(open('amicable.json')); Am = np.array(z['A']); Bm = np.array(z['B'])
    X = np.array([[0, 1], [1, 0]]); J = np.array([[0, 1], [-1, 0]])
    M = np.kron(J, Am) + 2 * np.kron(np.eye(2, dtype=int), Bm); Nn = np.kron(X, Am)
    rec = json.load(open('7628.json')); n = 7628; t = len(M); p = 129; s = n - t * (p - 1)
    q = s // 2 - 1; H = r6v.paley(s, 'II', q).astype(np.int64)
    rows, cols, rs, cs = rec['rows'], rec['cols'], rec['rs'], rec['cs']
    A = np.array([[rs[k] * H[rows[k], cols[l]] * cs[l] for l in range(t)] for k in range(t)])
    x = np.arange(p)
    chi = lambda qq: np.array([0] + [1 if pow(j, (qq - 1) // 2, qq) == 1 else -1 for j in range(1, qq)], dtype=np.int64)
    Dw = np.where(x % 3 != 0, chi(3)[x % 3], chi(43)[x % 43]); S = np.sign(M)
    K = np.repeat(A[None], p, axis=0); ii, jj = np.nonzero(Nn); K[:, ii, jj] = Dw[:, None] * Nn[ii, jj]; K[0, ii, jj] = M[ii, jj]
    ii, jj = np.nonzero((Nn == 0) & (M != 0)); K[:, ii, jj] = -S[ii, jj]; K[0, ii, jj] = S[ii, jj]
    finish(n, s, ['II', q], t, p, {'kind': 'cyclic', 'p': p}, A, rows, rs, cols, cs, cyc_words(K, t, p), None)
