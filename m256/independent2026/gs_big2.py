"""Cyclotomic GS (single group Z_q, index e) at modulus 256 via fourlist (sampled masks)."""
import numpy as np, sys, json, sympy as sp, time
from search import Group, cyclotomic_cats, setup, word_from_mask
from fourlist import fourlist
from gs_big import pafs

def main(q, e, sub, K, tries, seed=1, logf=None):
    log = (lambda s: (print(s, file=logf, flush=True))) if logf else print
    G = Group([q]); cat = cyclotomic_cats(q, e)
    c, sizes, Nrep, reps = setup(G, cat)
    rng = np.random.default_rng(seed)
    idx = np.unique(rng.integers(0, 1 << c, size=sub, dtype=np.int64)) if sub < (1 << c) else np.arange(1 << c)
    t0 = time.time(); P = pafs(c, Nrep, idx).astype(np.int16)
    log(f'q={q} e={e} cats={c} classes={len(reps)} words={len(P)} paf {time.time()-t0:.0f}s')
    Lall = np.arange(len(P))
    T = np.zeros(P.shape[1], dtype=np.int64)
    sol, it = fourlist(P, [Lall] * 4, T, list(range(K)), rng, tries=tries, log=log, t0=t0)
    if sol is None: log('none'); return None
    m4 = [int(idx[i]) for i in sol]
    W = np.stack([word_from_mask(cat, b) for b in m4])
    S = np.zeros(q, dtype=np.int64)
    for w in W: S += np.array([int(w @ np.roll(w, -u)) for u in range(q)])
    ok = bool(S[0] == 4 * q and np.all(S[1:] % 256 == 0))
    vals, cnt = np.unique(S[1:], return_counts=True)
    rec = dict(n=4 * q, q=q, e=e, g=int(sp.primitive_root(q)), masks=m4, ok=ok,
               row_sums=[int(w.sum()) for w in W],
               nonzero_paf_dist={int(vv): int(n) for vv, n in zip(vals, cnt)},
               words=[''.join('+' if vv > 0 else '-' for vv in w) for w in W])
    log(str({k: v for k, v in rec.items() if k != 'words'}))
    if ok: json.dump(rec, open(f'gs_cyc_{4*q}.json', 'w'), indent=1)
    return rec

if __name__ == '__main__':
    q, e, sub, K, tries = [int(x) for x in sys.argv[1:6]]
    main(q, e, sub, K, tries, logf=open(f'logs/gs_big2_{4*q}.log', 'a'))
