"""Screen (m,H) groups: is the P1 target reachable classwise (4-fold sums of single-word PAF values)?"""
import sys, os, math, json, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from search import Group, setup
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
L = 571
def reach(m, g):
    H = gen_subgroup(m, [g]); cat = orbit_cats(m, H); G = Group([m]); c, sizes, Nrep, reps = setup(G, cat)
    P = pafs(c, Nrep, np.arange(1 << c)).astype(np.int64) % 256; T = (4 * (m - L)) % 256
    for k in range(P.shape[1]):
        s1 = np.unique(P[:, k]); s2 = np.unique((s1[:, None] + s1[None, :]) % 256); s4 = set(((s2[:, None] + s2[None, :]) % 256).ravel().tolist())
        if T not in s4: return False
    return True
def opts(m, cmin, cmax):
    U = [u for u in range(1, m) if math.gcd(u, m) == 1]; seen = set(); out = []
    for g in U:
        H = gen_subgroup(m, [g])
        if H in seen or (m - 1) in H: continue
        seen.add(H); c = int(orbit_cats(m, H).max()) + 1
        if cmin <= c <= cmax:
            cl = int(orbit_cats(m, gen_subgroup(m, [g, m - 1])).max()); out.append((4 * c - 6 * cl, g, len(H), c, cl))
    return out
cmin, cmax = int(sys.argv[1]), int(sys.argv[2])
good = {}
for m in range(60, 512):
    for o in opts(m, cmin, cmax):
        if reach(m, o[1]): good.setdefault(m, []).append(o)
res = []
for m1 in range(60, 286):
    for a in good.get(m1, []):
        for b in good.get(L - m1, []): res.append((a[0] + b[0], m1, a, L - m1, b))
res.sort(key=lambda z: -z[0])
json.dump(res, open(f'reach_{cmin}_{cmax}.json', 'w'))
for r in res[:50]: print(r)
print(len(res))
