"""Single-group GS words (Lemma 5.1, one group) on a product of finite fields with cyclotomic classes:
4 class-constant words with combined PAF == 0 (mod 256) at every nonzero shift.  Pair-sum join."""
import sys, json, numpy as np, itertools as it
from fields import Group, OrbitGroup
qs = [int(v) for v in sys.argv[1].split('x')]; maxk = int(sys.argv[2])
import sympy as sp
res = []
for es in it.product(*[sp.divisors(q - 1) for q in qs]):
    if int(np.prod([e + 1 for e in es])) > maxk: continue
    G = Group(qs, list(es)); N, sz, reps = G.structure(); k = G.k
    if any(s == 0 for s in sz): continue
    nz = [c for c in range(k) if c != int(G.lab[0])]
    m = np.arange(1 << k); V = 1 - 2 * ((m[:, None] >> np.arange(k)) & 1)
    P = np.einsum('kcd,wc,wd->wk', N, V, V, optimize=True)[:, nz] % 256
    # dedupe P vectors
    uniq, idx = np.unique(P, axis=0, return_index=True)
    U = len(uniq)
    if U > 6000: print(qs, es, k, 'too many', U); continue
    I, J = np.triu_indices(U); S = (uniq[I] + uniq[J]) % 256
    tab = {}
    for q in range(len(I)): tab.setdefault(S[q].tobytes(), q)
    hit = None
    for q in range(len(I)):
        z = tab.get(((-S[q]) % 256).tobytes())
        if z is not None: hit = (I[q], J[q], I[z], J[z]); break
    print(qs, es, k, 'uniqueP', U, 'HIT' if hit else '-', flush=True)
    if hit:
        masks = [int(m[idx[h]]) for h in hit]
        res.append(dict(qs=qs, es=list(es), masks=masks)); break
json.dump(res, open(f'gs_prod_{sys.argv[1]}.json', 'w'))
