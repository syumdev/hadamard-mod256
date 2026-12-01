"""Two-group multigroup GS (Lemma A, checkGSN 256 2284): Z_m1 + Z_m2 = 571 cells.
Per group: many P1 4-tuples (combined PAF == 4(m-571) mod 256 at u != 0) by repeated 4-list
split iterations (all hits per iteration), closed under word permutations; then P2/P3 join on
row-sum vectors.  Exact recheck (mg2.verify).  No external data.
Usage: mg3.py m1 g1 m2 g2 iters"""
import sys, os, json, time, itertools, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
from fourlist import h64, pairs_on, hist2, cconv
from mg2 import verify, Lt
def collect(m, g, iters, rng, log, cap=6_000_000):
    H = gen_subgroup(m, [g]); cat = orbit_cats(m, H); c = int(cat.max()) + 1
    masks = np.arange(1 << c, dtype=np.int64); sizes = np.bincount(cat, minlength=c)
    rs = ((1 - 2 * ((masks[:, None] >> np.arange(c)) & 1)) @ sizes) % 256
    G = Group([m]); _, _, Nrep, reps = setup(G, cat)
    P = pafs(c, Nrep, masks).astype(np.int64) % 256
    R = P.shape[1]; T = np.full(R, (4 * (m - Lt)) % 256, dtype=np.int64)
    # dedupe words by (PAF, r) to shrink lists
    key = h64(np.concatenate([P, rs[:, None]], 1)); _, first = np.unique(key, return_index=True)
    Lw = np.sort(first)
    K = [0, 1] if R > 2 else [0]; Rr = [j for j in range(R) if j not in K]
    log(f'group m={m} g={g} |H|={len(H)} cats={c} classes={R} distinct(P,r)={len(Lw)}')
    if len(K) == 2:
        C12 = cconv(hist2(P[Lw][:, K]), hist2(P[Lw][:, K]))
        idx = (T[K][:, None, None] - np.indices((256, 256))) % 256
        score = C12 * C12[idx[0], idx[1]]; score = np.where(C12 <= cap, score, 0) * np.where(C12[idx[0], idx[1]] <= cap, 1, 0)
        tot = score.sum()
        if tot == 0: log('  no split'); return None, cat, c
        flat = score.ravel() / tot; nz = np.nonzero(flat)[0]
        vs = [np.array(divmod(k, 256)) for k in (nz if len(nz) <= iters else rng.choice(len(flat), size=iters, replace=False, p=flat))]
    else:
        vs = [np.array([v]) for v in range(256)]
    sols = []
    for v in vs:
        I1, J1 = pairs_on(P, Lw, Lw, K, v, cap=cap); I2, J2 = pairs_on(P, Lw, Lw, K, (T[K] - v) % 256, cap=cap)
        if I1 is None or I2 is None or len(I1) == 0 or len(I2) == 0: continue
        if Rr:
            k1 = h64((P[I1][:, Rr] + P[J1][:, Rr]) % 256); k2 = h64((T[Rr][None, :] - P[I2][:, Rr] - P[J2][:, Rr]) % 256)
        else:
            k1 = np.zeros(len(I1), np.int64); k2 = np.zeros(len(I2), np.int64)
        o = np.argsort(k2); ks = k2[o]; lo = np.searchsorted(ks, k1, 'left'); hi = np.searchsorted(ks, k1, 'right')
        for x in np.nonzero(hi > lo)[0]:
            for y in o[lo[x]:hi[x]]:
                q = (I1[x], J1[x], I2[y], J2[y])
                if np.all((P[q[0]] + P[q[1]] + P[q[2]] + P[q[3]] - T) % 256 == 0): sols.append(q)
            if len(sols) > 200000: break
    log(f'  P1 tuples found {len(sols)} from {len(vs)} splits')
    if not sols: return None, cat, c
    S = np.array(sols, dtype=np.int64)
    perms = np.array(list(itertools.permutations(range(4))))
    S = S[:, perms].reshape(-1, 4)
    S = np.unique(S, axis=0)
    return (masks[S], rs[S]), cat, c
if __name__ == '__main__':
    m1, g1, m2, g2, iters = map(int, sys.argv[1:6])
    logf = open(f'logs/mg3_{m1}_{g1}_{m2}_{g2}.log', 'a'); log = lambda s: print(s, file=logf, flush=True)
    rng = np.random.default_rng(1); t0 = time.time()
    A, cat1, _ = collect(m1, g1, iters, rng, log)
    B, cat2, _ = collect(m2, g2, iters, rng, log) if A is not None else (None, None, None)
    if A is None or B is None: log('no P1 tuples; stop'); sys.exit()
    (M1, R1), (M2, R2) = A, B
    log(f'  tuples(perm-closed) {len(M1)} {len(M2)}  {time.time()-t0:.0f}s')
    k1 = h64((R1[:, 1:] - R1[:, :1]) % 256); k2 = h64((R2[:, 1:] - R2[:, :1]) % 256)
    o = np.argsort(k2); ks = k2[o]; lo = np.searchsorted(ks, k1, 'left'); hi = np.searchsorted(ks, k1, 'right')
    nmatch = int((hi - lo).sum()); log(f'  P2 key matches {nmatch}')
    for i in np.nonzero(hi > lo)[0]:
        for j in o[lo[i]:hi[i]]:
            if np.all((R1[i, 1:] - R1[i, 0] - R2[j, 1:] + R2[j, 0]) % 256 == 0) and (R1[i].sum() + R2[j].sum()) % 256 == 0:
                ok, groups, r = verify([(m1, cat1, M1[i]), (m2, cat2, M2[j])])
                log(f'  HIT ok={ok} r={r}')
                if ok:
                    json.dump(dict(n=2284, groups=[dict(m=len(ws[0]), words=[''.join('+' if v > 0 else '-' for v in w) for w in ws]) for ws in groups],
                                   row_sums=r, spec=[m1, g1, m2, g2]), open(f'mg3_hit_{m1}_{m2}.json', 'w'), indent=1)
                    log('WROTE'); sys.exit()
    log(f'  no P2/P3 hit  {time.time()-t0:.0f}s')
