"""Bordered two-group GS (Z_1 + Z_{L-1}) at modulus 256 via fourlist.  See bordered.py."""
import numpy as np, sys, json, itertools as it, time
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from mg_cyc import check
from fourlist import fourlist, fourlist_hist
from gs_big import pafs
from bordered import rowsum_patterns
M = 256

def main(L, gens, K, tries, sub=None, seed=1, logf=None):
    log = (lambda s: print(s, file=logf, flush=True)) if logf else print
    m = L - 1; G = Group([m]); H = gen_subgroup(m, gens); cat = orbit_cats(m, H)
    c, sizes, Nrep, reps = setup(G, cat)
    rng = np.random.default_rng(seed)
    masks = np.arange(1 << c, dtype=np.int64) if (sub is None or sub >= (1 << c)) else np.unique(rng.integers(0, 1 << c, size=sub))
    t0 = time.time(); P = pafs(c, Nrep, masks).astype(np.int16)
    rs = ((1 - 2 * ((masks[:, None] >> np.arange(c)[None, :]) & 1)) @ sizes)
    log(f'L={L} m={m} |H|={len(H)} cats={c} shift classes={len(reps)} words={len(masks)} {time.time()-t0:.0f}s')
    T = np.full(P.shape[1], (-4) % M, dtype=np.int64)
    seen = set()
    for eps, r in rowsum_patterns():
        key = tuple(sorted(r))
        if key in seen: continue
        seen.add(key)
        lists = [np.nonzero(rs % M == x)[0] for x in key]
        if any(len(l) == 0 for l in lists): continue
        log(f'rowsums {key} list sizes {[len(l) for l in lists]}')
        sol, itn = fourlist_hist(P, lists, T, [0, 1], rng, tries=tries, log=log, t0=t0)
        if sol is None: continue
        ws = [word_from_mask(cat, int(masks[i])) for i in sol]
        d = None
        for eps2, r2 in rowsum_patterns():
            if [x % M for x in r2] == [int(w.sum()) % M for w in ws]:
                groups = [[np.array([e]) for e in eps2], ws]
                if check(L, groups):
                    rec = dict(n=4 * L, L=L, groups=[1, m], H=sorted(H), masks=[int(masks[i]) for i in sol],
                               eps=list(eps2), rowsums=[int(w.sum()) for w in ws],
                               words=[[('+' if e > 0 else '-') for e in eps2],
                                      [''.join('+' if v > 0 else '-' for v in w) for w in ws]])
                    json.dump(rec, open(f'bordered_{4*L}.json', 'w'), indent=1)
                    log('FOUND ' + str({k: v for k, v in rec.items() if k != 'words'}))
                    return rec
        log('candidate failed independent check')
    log('none')

if __name__ == '__main__':
    L = int(sys.argv[1]); gens = [int(x) for x in sys.argv[2].split(',')]
    K = int(sys.argv[3]); tries = int(sys.argv[4])
    main(L, gens, K, tries, logf=open(f'logs/bordered_{4*L}.log', 'a'))
