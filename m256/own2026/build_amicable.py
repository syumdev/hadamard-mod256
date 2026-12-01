"""Amicable lexicographic inflation (Round-12 7628 family, independent code), G = F_3 x F_43.
K = sum over blocks: X: M I + N D1, Y2: M I + c J (c = -M/2), Y0: c J (c free = corner sign);
D1 lexicographic skew character matrix; on sum-zero K K^T = M M^T + 43 N N^T (+128 defect, N N^T even).
Usage: build_amicable.py amicable.json seedkind q target out.packed"""
import sys, json, numpy as np, itertools as it
from build_dyadic import paley
def chi(q):
    sq = {x * x % q for x in range(1, q)}
    return np.array([0] + [1 if x in sq else -1 for x in range(1, q)])
AB = (3, 43)
def _grp():
    from fields import Group
    return Group(list(AB), [1, 1])
def D1():
    from build_lex import chi_tab
    G = _grp(); ca, _, _ = chi_tab(AB[0]); cb, _, _ = chi_tab(AB[1])
    return np.where(G.coords[:, 0] != 0, ca[G.coords[:, 0]], cb[G.coords[:, 1]]).astype(np.int64)
def circ(f):
    G = _grp(); p = G.p; X = np.arange(p); idx = np.zeros((p, p), dtype=np.int64)
    for g in range(p): idx[g] = G.plus(X, int(G.negate(np.array([g]))[0]))
    return f[idx]
def corner_match(H, A_fixed, free, tries, rng):
    """find rows/cols/signs so that the leading 8x8 block equals A at fixed entries; free[i][j] True
    where the entry may be either sign. Returns (X, A) with A the realised corner."""
    t = len(A_fixed); n = len(H)
    for trial in range(tries):
        rows = rng.choice(n, t, replace=False)
        for rs in it.product([1, -1], repeat=t - 1):
            sg = np.array((1,) + rs); R = H[rows] * sg[:, None]          # t x n
            cand = []
            for j in range(t):
                fx = ~free[:, j]; a = A_fixed[:, j]
                ok_p = np.all((R[fx] == a[fx, None]), axis=0)
                ok_m = np.all((R[fx] == -a[fx, None]), axis=0)
                cand.append((np.flatnonzero(ok_p), np.flatnonzero(ok_m)))
            if any(len(p) + len(m) == 0 for p, m in cand): continue
            # bipartite matching
            match = {}
            def aug(j, seen):
                for sgn, lst in ((1, cand[j][0]), (-1, cand[j][1])):
                    for c in lst:
                        if c in seen: continue
                        seen.add(c)
                        if c not in match or aug(match[c][0], seen):
                            match[c] = (j, sgn); return True
                return False
            if all(aug(j, set()) for j in range(t)):
                cols = [None] * t; cs = [0] * t
                for c, (j, sgn) in match.items(): cols[j] = int(c); cs[j] = sgn
                rest_r = [i for i in range(n) if i not in set(rows.tolist())]
                rest_c = [j for j in range(n) if j not in set(cols)]
                X = H[np.r_[rows, rest_r]][:, np.r_[cols, rest_c]].copy()
                X[:t] *= sg[:, None]; X[:, :t] *= np.array(cs)[None, :]
                A = X[:t, :t].copy()
                if not np.all(A[~free] == A_fixed[~free]): raise RuntimeError('corner mismatch')
                return X, A, dict(rows=[int(r) for r in rows], cols=cols, rowsigns=[int(v) for v in sg], colsigns=[int(v) for v in cs])
    raise RuntimeError('corner not found')
def main():
    global AB
    am = json.load(open(sys.argv[1])); kind, q, target, out = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
    if len(sys.argv) > 7: AB = (int(sys.argv[6]), int(sys.argv[7]))
    M = np.array(am['M']); N = np.array(am['N']); t = len(M); p = AB[0] * AB[1]; bb = AB[1]
    H = paley(kind, q); s = len(H)
    if s + t * (p - 1) != target: raise SystemExit('order arithmetic')
    if not (np.array_equal(M @ N.T, N @ M.T) and (p % 256 == 1 or np.all((N @ N.T) % 2 == 0))): raise SystemExit('amicable/defect')
    G = M @ M.T + bb * (N @ N.T)
    if np.any((G - s * np.eye(t, dtype=np.int64)) % 256): raise SystemExit(f'Gram {np.diag(G)} vs s={s}')
    typ = np.where(N != 0, 'X', np.where(M != 0, 'Y2', 'Y0'))
    A_fixed = np.where(typ == 'X', M, np.where(typ == 'Y2', M // 2, 1))
    free = typ == 'Y0'
    import os
    if os.environ.get('CORNER_FROM'):
        # Reuse a recorded corner (rows/cols/signs) instead of searching; it is re-checked below.
        from corner_dfs import apply
        cor = json.load(open(os.environ['CORNER_FROM']))['corner']
        X = apply(H, (cor['rows'], cor['rowsigns'], cor['cols'], cor['colsigns'])).astype(np.int64); A = X[:len(M), :len(M)].copy()
        if not np.all(A[~free] == A_fixed[~free]): raise SystemExit('recorded corner mismatch')
    elif len(M) <= 8:
        X, A, cor = corner_match(H, A_fixed, free, 4000, np.random.default_rng(3))
    else:
        from corner_dfs import find_c, apply
        sol = find_c(H, A_fixed, free, seed=3)
        if sol is None: raise SystemExit('corner not found (dfs)')
        X = apply(H, sol).astype(np.int64); A = X[:len(M), :len(M)].copy()
        if not np.all(A[~free] == A_fixed[~free]): raise SystemExit('corner mismatch')
        cor = dict(rows=sol[0], cols=sol[2], rowsigns=sol[1], colsigns=sol[3])
    print('corner found', cor, flush=True)
    d = D1(); Dm = circ(d); I = np.eye(p, dtype=np.int64); J = np.ones((p, p), dtype=np.int64)
    blocks = [[None] * t for _ in range(t)]
    for i in range(t):
        for j in range(t):
            if typ[i, j] == 'X': blocks[i][j] = M[i, j] * I + N[i, j] * Dm
            elif typ[i, j] == 'Y2': blocks[i][j] = M[i, j] * I - (M[i, j] // 2) * J
            else: blocks[i][j] = A[i, j] * J
    K = np.block(blocks)
    if not np.all(np.abs(K) == 1): raise SystemExit('K not binary')
    R = np.kron(np.eye(t, dtype=np.int64), np.ones((p, 1), dtype=np.int64))
    lhs = (K @ K.T) % 256; rhs = (s * np.eye(t * p, dtype=np.int64) + R @ (A @ A.T - s * np.eye(t, dtype=np.int64)) @ R.T) % 256
    print('Lemma4 eq1', np.array_equal(lhs, rhs), flush=True)
    Lm = (K @ R - R @ A)
    if np.any(Lm % 128): raise SystemExit('KR-RA not 128 L')
    print('L row sums even', np.all((Lm // 128).sum(axis=1) % 2 == 0))
    B, C, Dd = X[:t, t:], X[t:, :t], X[t:, t:]
    Y = np.block([[K, R @ B], [C @ R.T, Dd]])
    if Y.shape != (target, target) or not np.all(np.abs(Y) == 1): raise SystemExit('assembly')
    np.packbits(Y < 0, axis=1, bitorder='little').tofile(out)
    json.dump(dict(M=M.tolist(), N=N.tolist(), A=A.tolist(), seed=[kind, q], corner=cor, order=target, ab=list(AB)),
              open(out.replace('.packed', '.cert.json'), 'w'))
    print('built', target, out)
if __name__ == '__main__': main()
