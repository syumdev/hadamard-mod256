"""Single-group GS on Z_L (any L) at modulus 256: four words constant on the orbits of a
multiplier subgroup H <= (Z/L)^* (cyclotomic classes when L is prime); combined PAF = 0 mod 256
at every nonzero shift.  4-list search over (sampled) orbit masks; exact re-check of the hit."""
import numpy as np, sys, json, time, math
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from fourlist import fourlist_hist
from gs_big import pafs

def run(L, gens, sub, tries, seed=1, logf=None, tag=''):
    log = (lambda s: print(s, file=logf, flush=True)) if logf else print
    G = Group([L]); H = gen_subgroup(L, gens); cat = orbit_cats(L, H)
    c, sizes, Nrep, reps = setup(G, cat)
    rng = np.random.default_rng(seed)
    masks = np.arange(1 << c, dtype=np.int64) if sub >= (1 << c) else np.unique(rng.integers(0, 1 << c, size=sub))
    t0 = time.time(); P = pafs(c, Nrep, masks).astype(np.int16)
    log(f'n={4*L} L={L} H gens={gens} |H|={len(H)} -1inH={(L-1) in H} cats={c} classes={len(reps)} words={len(masks)} {time.time()-t0:.0f}s')
    T = np.zeros(P.shape[1], dtype=np.int64); Lall = np.arange(len(masks))
    sol, it = fourlist_hist(P, [Lall] * 4, T, [0, 1], rng, tries=tries, log=log, t0=t0)
    if sol is None: log('none'); return None
    ws = [word_from_mask(cat, int(masks[i])) for i in sol]
    S = np.zeros(L, dtype=np.int64)
    for w in ws: S += np.array([int(w @ np.roll(w, -u)) for u in range(L)])
    ok = bool(S[0] == 4 * L and np.all(S[1:] % 256 == 0))
    vals, cnt = np.unique(S[1:], return_counts=True)
    rec = dict(n=4 * L, L=L, H=sorted(H), H_gens=gens, masks=[int(masks[i]) for i in sol], cats=cat.tolist(), ok=ok,
               row_sums=[int(w.sum()) for w in ws], nonzero_paf_dist={int(v): int(n) for v, n in zip(vals, cnt)},
               words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
    log('RESULT ' + str({k: v for k, v in rec.items() if k not in ('words', 'cats', 'H')}))
    if ok: json.dump(rec, open(f'gs_orbit_{4*L}.json', 'w'), indent=1)
    return rec

def subgroup_options(L, cmin=6, cmax=26):
    U = [u for u in range(2, L) if math.gcd(u, L) == 1]; seen = {}; 
    for g in U:
        H = gen_subgroup(L, [g])
        if H in seen: continue
        cat = orbit_cats(L, H); c = int(cat.max()) + 1
        seen[H] = (g, c, (L - 1) in H)
    return sorted([v for v in seen.values() if cmin <= v[1] <= cmax], key=lambda z: (z[2], z[1]))

if __name__ == '__main__':
    L = int(sys.argv[1])
    if sys.argv[2] == 'list':
        for g, c, neg in subgroup_options(L): print(g, c, neg)
        sys.exit()
    gens = [int(x) for x in sys.argv[2].split(',')]
    sub = int(sys.argv[3]); tries = int(sys.argv[4])
    run(L, gens, sub, tries, logf=open(f'logs/gs_orbit_{4*L}.log', 'a'))
