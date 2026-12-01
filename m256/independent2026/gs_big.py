"""Cyclotomic GS search (large index e) at modulus 256 via a 4-list generalized-birthday
search over the PAF vectors of all 2^(e+1) class masks.  Same verification as gs_cyc.py."""
import numpy as np, sys, json, sympy as sp, time
from search import Group, cyclotomic_cats, setup, word_from_mask
from wagner import pairs_with, encode

def pafs(c, Nrep, masks=None, chunk=1 << 15):
    R = Nrep.shape[0]; Nf = Nrep.reshape(R, -1).T.astype(np.int32)
    if masks is None: masks = np.arange(1 << c, dtype=np.int64)
    out = np.zeros((len(masks), R), dtype=np.int16)
    for s in range(0, len(masks), chunk):
        m = masks[s:s + chunk]
        V = (1 - 2 * ((m[:, None] >> np.arange(c)[None, :]) & 1)).astype(np.int32)
        VV = (V[:, :, None] * V[:, None, :]).reshape(len(m), -1)
        out[s:s + len(m)] = (VV @ Nf) % 256
    return out

def main(q, e, sub=1 << 20, K=3, tries=400, seed=1):
    G = Group([q]); cat = cyclotomic_cats(q, e)
    c, sizes, Nrep, reps = setup(G, cat)
    rng = np.random.default_rng(seed)
    idx = np.unique(rng.integers(0, 1 << c, size=sub, dtype=np.int64)) if sub < (1 << c) else np.arange(1 << c)
    t0 = time.time(); U = pafs(c, Nrep, idx).astype(np.int64)
    print(f'q={q} e={e} cats={c} classes={len(reps)} words={len(U)} paf {time.time()-t0:.0f}s', flush=True)
    Kc = list(range(K)); Rc = list(range(K, U.shape[1]))
    for it in range(tries):
        a, b = rng.integers(len(U), size=2)
        v = (U[a, Kc] + U[b, Kc]) % 256
        I1, J1 = pairs_with(U, Kc, v)
        I2, J2 = pairs_with(U, Kc, (-v) % 256)
        k1 = encode((U[I1][:, Rc] + U[J1][:, Rc]) % 256)
        k2 = encode((-(U[I2][:, Rc] + U[J2][:, Rc])) % 256)
        common, i1, i2 = np.intersect1d(k1, k2, return_indices=True)
        if it % 1 == 0: print(f'it={it} pairs={len(I1)},{len(I2)} {time.time()-t0:.0f}s', flush=True)
        if len(common):
            x, y = i1[0], i2[0]
            m4 = [int(idx[I1[x]]), int(idx[J1[x]]), int(idx[I2[y]]), int(idx[J2[y]])]
            W = np.stack([word_from_mask(cat, bm) for bm in m4])
            S = np.zeros(q, dtype=np.int64)
            for w in W: S += np.array([int(w @ np.roll(w, -u)) for u in range(q)])
            ok = bool(S[0] == 4 * q and np.all(S[1:] % 256 == 0))
            vals, cnt = np.unique(S[1:], return_counts=True)
            rec = dict(n=4 * q, q=q, e=e, g=int(sp.primitive_root(q)), masks=m4, ok=ok,
                       row_sums=[int(w.sum()) for w in W],
                       nonzero_paf_dist={int(vv): int(n) for vv, n in zip(vals, cnt)},
                       words=[''.join('+' if vv > 0 else '-' for vv in w) for w in W])
            print({k: v for k, v in rec.items() if k != 'words'}, flush=True)
            if ok:
                json.dump(rec, open(f'gs_cyc_{4*q}.json', 'w'), indent=1); return rec
    print('none'); return None

if __name__ == '__main__':
    q, e = int(sys.argv[1]), int(sys.argv[2])
    main(q, e, sub=int(sys.argv[3]) if len(sys.argv) > 3 else 1 << 20, K=int(sys.argv[4]) if len(sys.argv) > 4 else 3)
