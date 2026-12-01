"""Multigroup GS planner for checkGSN 256 2284 (Lemma A, cyclic groups Z_m, sum m = 571).
For each Z_m (m <= 571) and multiplier subgroup H (any, cats <= CMAX), enumerate all 4-tuples of
H-orbit words satisfying P1 (combined PAF == 4(m-571) mod 256 at all u != 0) and record their
row-sum vectors mod 256.  Then search partitions of 571 into 2-3 such groups for P2,P3."""
import sys, os, math, itertools, numpy as np, json
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
Ltot = 571; CMAX = int(sys.argv[1]) if len(sys.argv) > 1 else 6
def groups_for(m):
    if m == 1: return [((), np.array([0]))]
    U = [u for u in range(1, m) if math.gcd(u, m) == 1]; seen = {}
    for g in U:
        H = gen_subgroup(m, [g])
        if H in seen: continue
        cat = orbit_cats(m, H); c = int(cat.max()) + 1
        seen[H] = (g, cat, c)
    return [((g,), cat) for H, (g, cat, c) in seen.items() if c <= CMAX]
def tuples(m, cat):
    c = int(cat.max()) + 1
    masks = np.arange(1 << c, dtype=np.int64)
    sizes = np.bincount(cat, minlength=c)
    rs = ((1 - 2 * ((masks[:, None] >> np.arange(c)) & 1)) @ sizes)
    if m == 1:
        P = np.zeros((len(masks), 0), dtype=np.int64)
    else:
        G = Group([m]); c2, sz, Nrep, reps = setup(G, cat); P = pafs(c, Nrep, masks).astype(np.int64)
    tgt = (4 * (m - Ltot)) % 256
    out = set()
    n = len(masks)
    for a, b in itertools.combinations_with_replacement(range(n), 2):
        pass
    # 4-tuples (ordered) via pair sums
    pairs = {}
    for a in range(n):
        for b in range(n):
            k = tuple(((P[a] + P[b]) % 256).tolist()); pairs.setdefault(k, []).append((a, b))
    for k, lst in pairs.items():
        need = tuple(((tgt - np.array(k, dtype=np.int64)) % 256).tolist()) if len(k) else ()
        if need in pairs:
            for (a, b) in lst:
                for (cc, d) in pairs[need]:
                    out.add(tuple(int(x) % 256 for x in (rs[a], rs[b], rs[cc], rs[d])))
    return out
cache = {}
def opts(m):
    if m not in cache:
        cache[m] = [(g, tuples(m, cat)) for g, cat in groups_for(m)]
        cache[m] = [x for x in cache[m] if x[1]]
    return cache[m]
def compatible(parts, sets):
    # P2: r_a - r_b constant vector; P3: R_a + R_b + 4(L - m_a - m_b) == 0
    key = lambda r: tuple((x - r[0]) % 256 for x in r)
    idx = []
    for S in sets:
        d = {}
        for r in S: d.setdefault(key(r), []).append(r)
        idx.append(d)
    common = set(idx[0])
    for d in idx[1:]: common &= set(d)
    for k in common:
        for combo in itertools.product(*[idx[a][k] for a in range(len(parts))]):
            if all((sum(combo[a]) + sum(combo[b]) + 4 * (Ltot - parts[a] - parts[b])) % 256 == 0
                   for a in range(len(parts)) for b in range(a + 1, len(parts))):
                return combo
    return None
ms = [m for m in range(1, Ltot + 1)]
good = {m: opts(m) for m in ms}
good = {m: v for m, v in good.items() if v}
print('usable m:', len(good), sorted(good)[:60], flush=True)
hits = []
for m1 in sorted(good):
    m2 = Ltot - m1
    if m2 < m1: break
    if m2 in good:
        for g1, S1 in good[m1]:
            for g2, S2 in good[m2]:
                r = compatible([m1, m2], [S1, S2])
                if r: print('HIT2', (m1, g1), (m2, g2), r, flush=True); hits.append(((m1, g1), (m2, g2), r))
for m1 in sorted(good):
    for m2 in sorted(good):
        m3 = Ltot - m1 - m2
        if m2 < m1 or m3 < m2: continue
        if m3 in good:
            for (g1, S1), (g2, S2), (g3, S3) in itertools.product(good[m1], good[m2], good[m3]):
                r = compatible([m1, m2, m3], [S1, S2, S3])
                if r: print('HIT3', (m1, g1), (m2, g2), (m3, g3), r, flush=True); hits.append(((m1, g1), (m2, g2), (m3, g3), r))
print('hits', len(hits))
json.dump([str(h) for h in hits], open(f'mg_plan_c{CMAX}.json', 'w'))
