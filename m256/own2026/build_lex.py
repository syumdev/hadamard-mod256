"""Lexicographic character inflation (Lemma 5.5 / Round-12 family, independent code) on F_a x F_b,
p = ab = 1 (mod 256), a,b = 3 (mod 4) prime powers.  D1(x,y) = chi_a(x) (x != 0), chi_b(y) (x = 0);
W = I + D1.  K = Q (x) W + (A - Q) (x) J, Q a weighing matrix W(t,w) whose nonzero signs match the seed
corner A (zero positions of Q are free corner entries).  Requires w(b+1) = s (mod 256).
Usage: build_lex.py a b Qspec seedkind q target out.packed
  Qspec: conf6 | conf10 | conf10x2 (block-diagonal of two order-10 conference matrices)"""
import sys, json, numpy as np, itertools as it
from fields import Group, field
from build_dyadic import paley
def chi_tab(q):
    add, mul, g = field(q); sq = {int(mul[x, x]) for x in range(1, q)}
    return np.array([0] + [1 if x in sq else -1 for x in range(1, q)]), add, mul
def conference(q):
    c, add, mul = chi_tab(q)
    neg = np.array([int(np.flatnonzero(add[x] == 0)[0]) for x in range(q)])
    Q = np.array([[c[add[y, neg[x]]] for y in range(q)] for x in range(q)])
    C = np.ones((q + 1, q + 1), dtype=np.int64); C[0, 0] = 0; C[1:, 1:] = Q
    assert np.array_equal(C @ C.T, q * np.eye(q + 1, dtype=np.int64))
    return C
def corner_blocks(H, A_fixed, free, blocks, rng, tries=20000):
    """find disjoint row/col sets per diagonal block (off-diagonal blocks are free)."""
    n = len(H); used_r, used_c = set(), set(); R_all, C_all, rs_all, cs_all = [], [], [], []
    for (lo, hi) in blocks:
        t = hi - lo; Af = A_fixed[lo:hi, lo:hi]; fr = free[lo:hi, lo:hi]
        E = np.array([(1,) + e for e in it.product((1, -1), repeat=t - 1)])   # row sign patterns
        found = None
        for trial in range(tries):
            avail_r = [i for i in range(n) if i not in used_r]
            rows = rng.choice(avail_r, t, replace=False)
            cols_av = np.array([j for j in range(n) if j not in used_c])
            V = H[np.ix_(rows, cols_av)]                                # t x m
            S = E[:, :, None] * V[None, :, :]                           # e x t x m
            okp = np.ones((len(E), t, len(cols_av)), dtype=bool); okm = okp.copy()
            for j in range(t):
                fx = ~fr[:, j]
                okp[:, j, :] = np.all(S[:, fx, :] == Af[fx, j][None, :, None], axis=1)
                okm[:, j, :] = np.all(S[:, fx, :] == -Af[fx, j][None, :, None], axis=1)
            good = np.all(okp.any(axis=2) | okm.any(axis=2), axis=1)
            for ei in np.flatnonzero(good):
                match = {}
                def aug(j, seen):
                    for sgn, lst in ((1, np.flatnonzero(okp[ei, j])), (-1, np.flatnonzero(okm[ei, j]))):
                        for c in lst:
                            if c in seen: continue
                            seen.add(c)
                            if c not in match or aug(match[c][0], seen):
                                match[c] = (j, sgn); return True
                    return False
                if all(aug(j, set()) for j in range(t)):
                    cols = [0] * t; cs = [0] * t
                    for c, (j, sgn) in match.items(): cols[j] = int(cols_av[c]); cs[j] = sgn
                    found = (list(map(int, rows)), cols, list(map(int, E[ei])), cs); break
            if found: break
        if not found: raise RuntimeError('corner block not found')
        R_all += found[0]; C_all += found[1]; rs_all += found[2]; cs_all += found[3]
        used_r |= set(found[0]); used_c |= set(found[1])
    t = len(A_fixed)
    rest_r = [i for i in range(n) if i not in set(R_all)]; rest_c = [j for j in range(n) if j not in set(C_all)]
    X = H[np.r_[R_all, rest_r]][:, np.r_[C_all, rest_c]].astype(np.int8)
    X[:t] *= np.array(rs_all, dtype=np.int8)[:, None]; X[:, :t] *= np.array(cs_all, dtype=np.int8)[None, :]
    A = X[:t, :t].astype(np.int64)
    if not np.all(A[~free] == A_fixed[~free]): raise RuntimeError('corner mismatch')
    return X, A, dict(rows=R_all, cols=C_all, rowsigns=rs_all, colsigns=cs_all)
def main():
    a, b, qspec, kind, q, target, out = int(sys.argv[1]), int(sys.argv[2]), sys.argv[3], sys.argv[4], int(sys.argv[5]), int(sys.argv[6]), sys.argv[7]
    p = a * b
    if p % 256 != 1 or a % 4 != 3 or b % 4 != 3: raise SystemExit('need p = 1 mod 256, a,b = 3 mod 4')
    if qspec == 'conf6': Q = conference(5); blocks = [(0, 6)]
    elif qspec == 'conf10': Q = conference(9); blocks = [(0, 10)]
    elif qspec == 'conf10x2':
        C = conference(9); Q = np.zeros((20, 20), dtype=np.int64); Q[:10, :10] = C; Q[10:, 10:] = C; blocks = [(0, 10), (10, 20)]
    t = len(Q); w = int((Q @ Q.T)[0, 0])
    if not np.array_equal(Q @ Q.T, w * np.eye(t, dtype=np.int64)): raise SystemExit('Q not weighing')
    H = paley(kind, q); s = len(H)
    if s + t * (p - 1) != target: raise SystemExit('arithmetic')
    if (w * (b + 1) - s) % 256: raise SystemExit(f'w(b+1)={w*(b+1)} != s={s} mod 256')
    free = (Q == 0); A_fixed = np.where(free, 1, Q)
    X, A, cor = corner_blocks(H, A_fixed, free, blocks, np.random.default_rng(4))
    del H
    print('corner found', flush=True)
    G = Group([a, b], [1, 1])
    ca, _, _ = chi_tab(a); cb, _, _ = chi_tab(b)
    cx, cy = G.coords[:, 0], G.coords[:, 1]
    d = np.where(cx != 0, ca[cx], cb[cy]).astype(np.int64)
    if not np.array_equal(d[G.negate(np.arange(p))], -d): raise SystemExit('D1 not skew')
    X_ = np.arange(p); idx = np.zeros((p, p), dtype=np.int64)
    for g in range(p): idx[g] = G.plus(X_, int(G.negate(np.array([g]))[0]))
    Dm = d[idx]                                  # Dm[g,h] = d(h - g)
    Wm = (np.eye(p, dtype=np.int64) + Dm)
    WW = Wm @ Wm.T
    # Gram of W on sum-zero: (b+1) I + multiples of J and of the F_b-subgroup indicator times (p-1)
    N = target; Y = np.empty((N, N), dtype=np.int8)
    for i in range(t):
        for j in range(t):
            blk = Q[i, j] * Wm + (A[i, j] - Q[i, j]) * np.ones((p, p), dtype=np.int64)
            if not np.all(np.abs(blk) == 1): raise SystemExit('block not binary')
            Y[i * p:(i + 1) * p, j * p:(j + 1) * p] = blk.astype(np.int8)
    tp = t * p
    Y[:tp, tp:] = np.repeat(X[:t, t:], p, axis=0)
    Y[tp:, :tp] = np.repeat(X[t:, :t], p, axis=1)
    Y[tp:, tp:] = X[t:, t:]
    np.packbits(Y < 0, axis=1, bitorder='little').tofile(out)
    json.dump(dict(a=a, b=b, Q=Q.tolist(), A=A.tolist(), seed=[kind, q], corner=cor, order=N),
              open(out.replace('.packed', '.cert.json'), 'w'))
    print('built', N, out)
if __name__ == '__main__': main()
