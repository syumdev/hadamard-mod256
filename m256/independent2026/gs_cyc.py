"""Single-group cyclotomic GS search at modulus 256 (cf. addendum256/rediscover.py method):
four words on Z_q (q prime) constant on {0} and on the e cyclotomic classes of index e;
require combined PAF = 0 (mod 256) at every nonzero shift.  All 2^(e+1) masks per word,
hash on pair sums.  Hits are re-verified by direct PAF over all q-1 shifts."""
import numpy as np, sys, json, sympy as sp
from search import Group, cyclotomic_cats, setup, paf_vectors, word_from_mask

def gs_search(q, e, want=1, limit_pairs=30_000_000):
    G = Group([q]); cat = cyclotomic_cats(q, e)
    c, sizes, Nrep, reps = setup(G, cat)
    masks = np.arange(1 << c, dtype=np.int64)
    P = paf_vectors(masks, Nrep, c) % 256
    # canonical: words with mask bit0 (value at 0) arbitrary; dedupe by PAF vector
    uniq = {}
    for i in range(len(masks)): uniq.setdefault(P[i].tobytes(), i)
    U = np.array(sorted(uniq.values())); PU = P[U]; L = len(U)
    print(f'q={q} e={e} cats={c} shift classes={len(reps)} distinct PAF vectors={L}', flush=True)
    if L * (L + 1) // 2 > limit_pairs: print('too many pairs'); return []
    keys = {}
    sols = []
    for x in range(L):
        S = (PU[x][None, :] + PU[x:]) % 256
        for y in range(S.shape[0]):
            keys.setdefault(S[y].tobytes(), (U[x], U[x + y]))
    for k, (i, j) in keys.items():
        z = ((-np.frombuffer(k, dtype=np.int64)) % 256).tobytes()
        if z in keys:
            k2, l2 = keys[z]
            m4 = [int(masks[i]), int(masks[j]), int(masks[k2]), int(masks[l2])]
            sols.append(m4)
            if len(sols) >= want: break
    out = []
    for m4 in sols:
        W = np.stack([word_from_mask(cat, b) for b in m4])
        S = np.zeros(q, dtype=np.int64)
        for w in W: S += np.array([int(w @ np.roll(w, -u)) for u in range(q)])
        ok = bool(S[0] == 4 * q and np.all(S[1:] % 256 == 0))
        vals, cnt = np.unique(S[1:], return_counts=True)
        out.append(dict(n=4 * q, q=q, e=e, g=int(sp.primitive_root(q)), masks=m4, ok=ok,
                        row_sums=[int(w.sum()) for w in W],
                        nonzero_paf_dist={int(v): int(n) for v, n in zip(vals, cnt)},
                        words=[''.join('+' if v > 0 else '-' for v in w) for w in W]))
    return out

if __name__ == '__main__':
    q, e = int(sys.argv[1]), int(sys.argv[2])
    res = gs_search(q, e, want=int(sys.argv[3]) if len(sys.argv) > 3 else 1)
    for r in res: print({k: v for k, v in r.items() if k != 'words'})
    if res: json.dump(res[0], open(f'gs_cyc_{4*q}.json', 'w'), indent=1)
