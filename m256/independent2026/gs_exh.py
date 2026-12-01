"""Exhaustive single-group orbit GS search at modulus 256 (all quadruples of orbit masks, via all
pair sums of distinct PAF vectors).  Same record/verification as gs_orbit.py."""
import numpy as np, sys, json, time
from search import Group, setup, word_from_mask
from orbits import gen_subgroup, orbit_cats
from gs_big import pafs
from fourlist import h64

def run(L, gens, logf=None, chunk=2_000_000):
    log = (lambda s: print(s, file=logf, flush=True)) if logf else print
    G = Group([L]); H = gen_subgroup(L, gens); cat = orbit_cats(L, H)
    c, sizes, Nrep, reps = setup(G, cat)
    masks = np.arange(1 << c, dtype=np.int64)
    P = pafs(c, Nrep, masks).astype(np.int64)
    U, first = np.unique(P, axis=0, return_index=True)
    N = len(U); t0 = time.time()
    log(f'EXH n={4*L} L={L} gens={gens} |H|={len(H)} cats={c} classes={len(reps)} distinct={N}')
    I, J = np.triu_indices(N)
    keys = np.empty(len(I), dtype=np.int64)
    for s in range(0, len(I), chunk):
        keys[s:s+chunk] = h64((U[I[s:s+chunk]] + U[J[s:s+chunk]]) % 256)
    order = np.argsort(keys); ks = keys[order]
    for s in range(0, len(I), chunk):
        need = h64((-(U[I[s:s+chunk]] + U[J[s:s+chunk]])) % 256)
        pos = np.searchsorted(ks, need); pos = np.minimum(pos, len(ks) - 1)
        hit = np.nonzero(ks[pos] == need)[0]
        for h in hit:
            a, b = I[s + h], J[s + h]; p = order[pos[h]]; cc, d = I[p], J[p]
            if np.all((U[a] + U[b] + U[cc] + U[d]) % 256 == 0):
                m4 = [int(masks[first[x]]) for x in (a, b, cc, d)]
                ws = [word_from_mask(cat, m) for m in m4]
                S = np.zeros(L, dtype=np.int64)
                for w in ws: S += np.array([int(w @ np.roll(w, -u)) for u in range(L)])
                ok = bool(S[0] == 4 * L and np.all(S[1:] % 256 == 0))
                vals, cnt = np.unique(S[1:], return_counts=True)
                rec = dict(n=4 * L, L=L, H=sorted(H), H_gens=gens, masks=m4, cats=cat.tolist(), ok=ok,
                           row_sums=[int(w.sum()) for w in ws], nonzero_paf_dist={int(v): int(n) for v, n in zip(vals, cnt)},
                           words=[''.join('+' if v > 0 else '-' for v in w) for w in ws])
                log('RESULT ' + str({k: v for k, v in rec.items() if k not in ('words', 'cats', 'H')}))
                if ok: json.dump(rec, open(f'gs_orbit_{4*L}.json', 'w'), indent=1); return rec
    log(f'EXH none (exhaustive over {N} distinct PAF vectors, {len(I)} pairs) {time.time()-t0:.0f}s')

if __name__ == '__main__':
    L = int(sys.argv[1]); gens = [int(x) for x in sys.argv[2].split(',')]
    run(L, gens, logf=open(f'logs/gs_orbit_{4*L}.log', 'a'))
