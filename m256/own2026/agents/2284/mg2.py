"""Two-group (and Z_1-augmented) multigroup GS for checkGSN 256 2284 (Lemma A): cyclic groups
Z_m1, Z_m2 (m1+m2 = 571), words constant on orbits of multiplier subgroups H_a (-1 not in H_a).
Per group: all ordered 4-tuples with P1 (combined PAF == 4(m_a-571) mod 256 at u != 0), by an exact
pair-sum join; then P2/P3 join on row-sum vectors.  Exact recheck of any hit.  No external data."""
import sys, os, math, itertools, json, time, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
from fourlist import h64
Lt = 571
def p1_tuples(m, H, cap=30_000_000):
    cat = orbit_cats(m, H); c = int(cat.max()) + 1
    masks = np.arange(1 << c, dtype=np.int64)
    sizes = np.bincount(cat, minlength=c)
    rs = (1 - 2 * ((masks[:, None] >> np.arange(c)) & 1)) @ sizes
    G = Group([m]); _, _, Nrep, reps = setup(G, cat)
    P = pafs(c, Nrep, masks).astype(np.int64)
    tgt = (4 * (m - Lt)) % 256
    n = len(masks); I, J = np.divmod(np.arange(n * n, dtype=np.int64), n)
    kab = h64((P[I] + P[J]) % 256); kcd = h64((tgt - P[I] - P[J]) % 256)
    o = np.argsort(kab); ks = kab[o]
    lo = np.searchsorted(ks, kcd, 'left'); hi = np.searchsorted(ks, kcd, 'right')
    cnt = hi - lo; tot = int(cnt.sum())
    if tot > cap: return None, cat
    CD = np.repeat(np.arange(n * n), cnt)
    AB = o[np.repeat(lo, cnt) + (np.arange(tot) - np.repeat(np.cumsum(cnt) - cnt, cnt))]
    T = np.stack([I[AB], J[AB], I[CD], J[CD]], 1)
    ok = np.all((P[T[:, 0]] + P[T[:, 1]] + P[T[:, 2]] + P[T[:, 3]] - tgt) % 256 == 0, axis=1)
    T = T[ok]
    return (T, rs[T] % 256), cat
def solve(g1, g2, log):
    (m1, H1), (m2, H2) = g1, g2
    A, cat1 = p1_tuples(m1, H1); B, cat2 = p1_tuples(m2, H2)
    if A is None or B is None: log(f'  cap exceeded'); return None
    (T1, R1), (T2, R2) = A, B
    log(f'  tuples {len(T1)} {len(T2)}')
    if len(T1) == 0 or len(T2) == 0: return None
    k1 = h64((R1[:, 1:] - R1[:, :1]) % 256); k2 = h64((R2[:, 1:] - R2[:, :1]) % 256)
    o = np.argsort(k2); ks = k2[o]
    lo = np.searchsorted(ks, k1, 'left'); hi = np.searchsorted(ks, k1, 'right')
    for i in np.nonzero(hi > lo)[0]:
        for j in o[lo[i]:hi[i]]:
            if np.all((R1[i, 1:] - R1[i, 0] - R2[j, 1:] + R2[j, 0]) % 256 == 0) and \
               (R1[i].sum() + R2[j].sum()) % 256 == 0:
                return [(m1, cat1, T1[i]), (m2, cat2, T2[j])]
    return None
def verify(sol):
    groups = [[word_from_mask(cat, int(x)) for x in T] for (m, cat, T) in sol]
    ok = True
    for ws in groups:
        m = len(ws[0]); S = sum(np.array([int(w @ np.roll(w, -u)) for u in range(m)]) for w in ws)
        ok &= S[0] == 4 * m and bool(np.all((S[1:] - 4 * (m - Lt)) % 256 == 0))
    r = [[int(w.sum()) for w in ws] for ws in groups]
    for a in range(len(r)):
        for b in range(a + 1, len(r)):
            ok &= len({(r[a][i] - r[b][i]) % 256 for i in range(4)}) == 1
            ok &= (sum(r[a]) + sum(r[b]) + 4 * (Lt - len(groups[a][0]) - len(groups[b][0]))) % 256 == 0
    return bool(ok), groups, r
def opts(m, cmin, cmax):
    U = [u for u in range(1, m) if math.gcd(u, m) == 1]; seen = set(); out = []
    for g in U:
        H = gen_subgroup(m, [g])
        if H in seen or (m - 1) in H: continue
        seen.add(H); c = int(orbit_cats(m, H).max()) + 1
        if cmin <= c <= cmax:
            cl = int(orbit_cats(m, gen_subgroup(m, [g, m - 1])).max())
            out.append((4 * c - 6 * cl, g, H, c, cl))
    return out
if __name__ == '__main__':
    cmin, cmax, minslack = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    logf = open(f'logs/mg2_{cmin}_{cmax}_{minslack}.log', 'a'); log = lambda s: print(s, file=logf, flush=True)
    O = {m: opts(m, cmin, cmax) for m in range(2, Lt)}
    cand = []
    for m1 in range(2, Lt // 2 + 1):
        m2 = Lt - m1
        for a in O[m1]:
            for b in O[m2]:
                if a[0] + b[0] >= minslack: cand.append((a[0] + b[0], m1, a, m2, b))
    cand.sort(key=lambda z: -z[0]); log(f'{len(cand)} candidate pairs')
    for sl, m1, a, m2, b in cand:
        t0 = time.time()
        log(f'pair m1={m1} g={a[1]} c={a[3]} cl={a[4]} | m2={m2} g={b[1]} c={b[3]} cl={b[4]} slack={sl}')
        sol = solve((m1, a[2]), (m2, b[2]), log)
        log(f'  {time.time()-t0:.0f}s')
        if sol:
            ok, groups, r = verify(sol); log(f'  HIT ok={ok} r={r}')
            if ok:
                json.dump(dict(n=2284, groups=[dict(m=len(ws[0]), words=[''.join('+' if v > 0 else '-' for v in w) for w in ws]) for ws in groups],
                               row_sums=r), open('mg2_hit.json', 'w'), indent=1)
                break
