"""Per-group P1 feasibility table for the 2284 multigroup search: for every Z_m (2<=m<=569) and
cyclic multiplier subgroup H (any; with or without -1) with cats in [cmin,cmax], all ordered P1
4-tuples (mg2.p1_tuples); saves row-sum vectors mod 256 to feas/<m>_<g>.npy."""
import sys, os, math, time, numpy as np
from mg2 import p1_tuples, gen_subgroup, orbit_cats, Lt
cmin, cmax = int(sys.argv[1]), int(sys.argv[2])
os.makedirs('feas', exist_ok=True)
log = open(f'logs/feas_{cmin}_{cmax}.log', 'a')
for m in range(2, Lt - 1):
    U = [u for u in range(1, m) if math.gcd(u, m) == 1]; seen = set()
    for g in U:
        H = gen_subgroup(m, [g])
        if H in seen: continue
        seen.add(H); c = int(orbit_cats(m, H).max()) + 1
        if not (cmin <= c <= cmax): continue
        f = f'feas/{m}_{g}.npy'
        if os.path.exists(f): continue
        t0 = time.time(); A, cat = p1_tuples(m, H)
        if A is None: print(m, g, c, 'cap', file=log, flush=True); continue
        T, R = A; np.save(f, R.astype(np.uint8))
        print(m, g, c, len(R), f'{time.time()-t0:.0f}s', file=log, flush=True)
