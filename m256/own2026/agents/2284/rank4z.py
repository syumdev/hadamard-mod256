"""Own code: rank-4 GS patch search (Lean rank4_step / rank4_of_hadamard) on cyclic G = Z_m for 2284:
four +-1 words constant on orbits of a multiplier subgroup H <= (Z/m)^*, every word sum == 1 (mod 256),
combined PAF == T = 4 - s (mod 256) at all u != 0.  Exhaustive 4-sum over distinct PAF vectors (four1.c).
Usage: python3 rank4z.py m T [maxcats]"""
import sys, os, math, json, subprocess, numpy as np
sys.path.insert(0, os.path.join(os.path.dirname(os.path.abspath(__file__)), '..', '..', '..', 'independent2026'))
from orbits import gen_subgroup, orbit_cats
m = int(sys.argv[1]); T = int(sys.argv[2]) % 256; CM = int(sys.argv[3]) if len(sys.argv) > 3 else 22
U = [u for u in range(1, m) if math.gcd(u, m) == 1]
subs = {}
for g in U:
    for h in [1] + U[:40]:
        H = gen_subgroup(m, [g, h])
        if H not in subs: subs[H] = (g, h)
x = np.arange(m)
for H, gens in sorted(subs.items(), key=lambda kv: -len(kv[0])):
    cat = orbit_cats(m, H); c = int(cat.max()) + 1
    if c > CM: continue
    Hn = gen_subgroup(m, list(H) [:1] + [m - 1] + list(gens))
    cl = orbit_cats(m, gen_subgroup(m, [gens[0], gens[1], m - 1]))
    reps = [int(np.nonzero(cl == k)[0][0]) for k in range(1, int(cl.max()) + 1)]
    if len(reps) > 17: continue
    N = np.zeros((len(reps), c, c), dtype=np.int64)
    for r_, u in enumerate(reps): np.add.at(N[r_], (cat, cat[(x + u) % m]), 1)
    sz = np.bincount(cat, minlength=c); d = {}
    for s0 in range(0, 1 << c, 1 << 16):
        mm = np.arange(s0, min(1 << c, s0 + (1 << 16)), dtype=np.int64)
        V = 1 - 2 * ((mm[:, None] >> np.arange(c)[None, :]) & 1)
        sel = np.where((V @ sz) % 256 == 1)[0]
        if not len(sel): continue
        P = np.einsum('mi,rij,mj->mr', V[sel], N, V[sel])
        for j, row in zip(mm[sel], P): d.setdefault(tuple(int(v) for v in row), int(j))
    vecs = list(d); print(f'm={m} |H|={len(H)} gens={gens} -1in={(m-1) in H} orbits={c} classes={len(reps)} vecs={len(vecs)}', end=' ', flush=True)
    if not vecs: print(); continue
    A = np.array(vecs, dtype=np.int32); fn = f'four_z{m}.bin'
    with open(fn, 'wb') as f: np.array([len(vecs), A.shape[1], T], dtype=np.int32).tofile(f); A.tofile(f)
    out = subprocess.run(['./four1', fn, '1'], capture_output=True, text=True)
    print(out.stderr.strip(), flush=True)
    if out.stdout.strip():
        q = [int(v) for v in out.stdout.split()[:4]]; ms = [d[vecs[i]] for i in q]
        ws = [1 - 2 * ((mm_ >> cat) & 1) for mm_ in ms]
        tot = sum(np.array([int(w @ np.roll(w, -u)) for u in range(m)]) for w in ws)
        assert tot[0] == 4 * m and all((tot[u] - T) % 256 == 0 for u in range(1, m))
        assert all(int(w.sum()) % 256 == 1 for w in ws)
        rec = dict(group=f'Z{m}', T=T, H=sorted(H), gens=list(gens), masks=ms, cat=cat.tolist(), sums=[int(w.sum()) for w in ws],
                   words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
        json.dump(rec, open(f'rank4z_{m}_T{T}_H{len(H)}.json', 'w')); print('FOUND', rec['sums']); break
