"""Own code: cyclotomic (index e) GS words on F_659 for a modular GS witness of order 2636.
Computes, for every mask (bit0 = value at 0, bit 1+j = class g^(j mod e); set bit = -1),
the PAF at one representative of every class orbit under <g^e, -1>, exactly (integers)."""
import numpy as np, sympy as sp, sys
import os; q = int(os.environ.get("Q", 659))
def setup(e):
    g = int(sp.primitive_root(q)); cat = np.zeros(q, dtype=np.int64); x = 1
    for k in range(q - 1):
        cat[x] = 1 + (k % e); x = x * g % q
    # orbit reps of shifts under multiplication by <g^e,-1>
    neg_cls = cat[q - 1] - 1          # class index of -1
    reps = []; seen = set()
    for j in range(e):
        if j in seen: continue
        seen.add(j); seen.add((j + neg_cls) % e)
        reps.append(pow(g, j, q))
    c = e + 1
    N = np.zeros((len(reps), c, c), dtype=np.int64)
    xs = np.arange(q)
    for r, u in enumerate(reps):
        np.add.at(N[r], (cat, cat[(xs + u) % q]), 1)
    return g, cat, reps, N
def pafs(e, N, masks):
    c = e + 1
    V = 1 - 2 * ((masks[:, None] >> np.arange(c)[None, :]) & 1)
    P = np.einsum('mi,rij,mj->mr', V, N, V)
    sizes = np.bincount(np.arange(1), minlength=1)
    return V, P
if __name__ == '__main__':
    e = int(sys.argv[1])
    g, cat, reps, N = setup(e)
    masks = np.arange(1 << (e + 1))
    V, P = pafs(e, N, masks)
    sz = np.bincount(cat, minlength=e + 1)
    r = V @ sz
    # direct check of a few masks
    for m in [1, 5, 12345 % len(masks)]:
        w = 1 - 2 * ((m >> cat) & 1)
        for k, u in enumerate(reps):
            assert int(w @ np.roll(w, -u)) == P[m, k]
    print('g', g, 'reps', reps, 'orbits', len(reps), 'words', len(masks))
    np.savez(f'paf_q{q}_e{e}.npz', P=P, r=r, g=g, cat=cat, reps=np.array(reps))
