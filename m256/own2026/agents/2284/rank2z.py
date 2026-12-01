"""Own code: rank-2 patch search (Lean rank2_step) on cyclic Z_m for 2284: two +-1 words constant on
orbits of a multiplier subgroup H, sums == 1 (mod 256), PAF0+PAF1 == T = 2 - s (mod 256) at u != 0.
Exact 2-sum by hashing.  Usage: python3 rank2z.py m T [maxcats]"""
import sys, os, math, json, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from orbits import gen_subgroup, orbit_cats
m = int(sys.argv[1]); T = int(sys.argv[2]) % 256; CM = int(sys.argv[3]) if len(sys.argv) > 3 else 26
U = [u for u in range(1, m) if math.gcd(u, m) == 1]; subs = {}
for g in U:
    for h in [1] + U[:30]:
        H = gen_subgroup(m, [g, h]); subs.setdefault(H, (g, h))
x = np.arange(m)
for H, gens in sorted(subs.items(), key=lambda kv: -len(kv[0])):
    cat = orbit_cats(m, H); c = int(cat.max()) + 1
    if c > CM: continue
    cl = orbit_cats(m, gen_subgroup(m, [gens[0], gens[1], m - 1]))
    reps = [int(np.nonzero(cl == k)[0][0]) for k in range(1, int(cl.max()) + 1)]
    N = np.zeros((len(reps), c, c), dtype=np.int64)
    for r_, u in enumerate(reps): np.add.at(N[r_], (cat, cat[(x + u) % m]), 1)
    sz = np.bincount(cat, minlength=c); d = {}
    for s0 in range(0, 1 << c, 1 << 16):
        mm = np.arange(s0, min(1 << c, s0 + (1 << 16)), dtype=np.int64)
        V = 1 - 2 * ((mm[:, None] >> np.arange(c)[None, :]) & 1)
        sel = np.where((V @ sz) % 256 == 1)[0]
        if not len(sel): continue
        P = np.einsum('mi,rij,mj->mr', V[sel], N, V[sel]) % 256
        for j, row in zip(mm[sel], P): d.setdefault(row.tobytes(), int(j))
    hit = None
    for k, j in d.items():
        need = ((T - np.frombuffer(k, dtype=np.int64)) % 256).tobytes()
        if need in d: hit = (j, d[need]); break
    print(f'm={m} |H|={len(H)} gens={gens} orbits={c} classes={len(reps)} vecs={len(d)} hit={hit}', flush=True)
    if hit:
        ws = [1 - 2 * ((mm_ >> cat) & 1) for mm_ in hit]
        tot = sum(np.array([int(w @ np.roll(w, -u)) for u in range(m)]) for w in ws)
        assert tot[0] == 2 * m and all((tot[u] - T) % 256 == 0 for u in range(1, m))
        json.dump(dict(group=f'Z{m}', T=T, H=sorted(H), gens=list(gens), masks=list(hit), cat=cat.tolist(),
                       sums=[int(w.sum()) for w in ws], words=[''.join('+' if v > 0 else '-' for v in w) for w in ws]),
                  open(f'rank2z_{m}_T{T}_H{len(H)}.json', 'w')); print('FOUND'); break
