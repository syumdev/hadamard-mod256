"""Search for rank-2 / rank-4 word systems for the M256 inflation lemma.

Words are +-1 functions on an abelian group G (|G| = 1 mod 128) that are constant on a
partition of G into "categories" (cyclotomic classes, products of quadratic-character
classes, ...).  Required (Lean rank2_step / rank4_step):
  * each word sum = 1 (mod 256)
  * sum_k PAF(w_k)(u) = t - a (mod 256) for every u != 0  (t = rank, a = seed residue)
PAF is computed exactly from the category intersection counts N(u)[i,j]; every candidate is
re-checked afterwards by a direct FFT-free integer PAF over the whole group (verify_words).
"""
import itertools as it, json, sys, numpy as np, sympy as sp

class Group:
    def __init__(self, mods):
        self.mods = tuple(mods); self.n = int(np.prod(mods))
        idx = np.arange(self.n); coords = []
        for m in reversed(self.mods):
            coords.append(idx % m); idx = idx // m
        self.coords = np.stack(coords[::-1], 1)  # n x d
    def index(self, coords):
        r = np.zeros(len(coords), dtype=np.int64)
        for k, m in enumerate(self.mods):
            r = r * m + (coords[:, k] % m)
        return r
    def add_table_row(self, u):  # x -> x+u as index array
        return self.index(self.coords + self.coords[u])

def cyclotomic_cats(p, e):
    g = sp.primitive_root(p); cat = np.zeros(p, dtype=np.int64); x = 1
    for k in range(p - 1):
        cat[x] = 1 + (k % e); x = x * g % p
    return cat

def intersection_counts(G, cat, c):
    Ind = np.zeros((c, G.n), dtype=np.int64); Ind[cat, np.arange(G.n)] = 1
    N = np.zeros((G.n, c, c), dtype=np.int64)
    for u in range(G.n):
        sh = G.add_table_row(u)  # x+u
        N[u] = Ind @ Ind[:, np.argsort(sh)].T  # Ind_j(x+u): column x of shifted -> Ind[:, sh[x]]
    return N

def intersection_counts2(G, cat, c):
    N = np.zeros((G.n, c, c), dtype=np.int64)
    for u in range(G.n):
        sh = G.add_table_row(u)
        np.add.at(N[u], (cat, cat[sh]), 1)
    return N

def masks_ok_sum(sizes, mod=256):
    c = len(sizes); out = []
    for bits in range(1 << c):
        v = 1 - 2 * ((bits >> np.arange(c)) & 1)
        if int(v @ sizes) % mod == 1: out.append(bits)
    return np.array(out, dtype=np.int64)

def paf_vectors(masks, Nrep, c, chunk=1 << 16):
    out = np.zeros((len(masks), Nrep.shape[0]), dtype=np.int64)
    Nf = Nrep.reshape(Nrep.shape[0], -1).T  # c*c x R
    for s in range(0, len(masks), chunk):
        m = masks[s:s + chunk]
        V = 1 - 2 * ((m[:, None] >> np.arange(c)[None, :]) & 1)
        VV = (V[:, :, None] * V[:, None, :]).reshape(len(m), -1)
        out[s:s + chunk] = VV @ Nf
    return out

def word_from_mask(cat, bits):
    return 1 - 2 * ((bits >> cat) & 1)

def verify_words(G, words, t, a):
    """Direct check over all shifts: returns (ok, info)."""
    words = [np.asarray(w, dtype=np.int64) for w in words]
    for w in words:
        if not np.all(np.abs(w) == 1): return False, 'alphabet'
        if int(w.sum()) % 256 != 1: return False, 'sum %d' % int(w.sum())
    bad = 0; tot = {}
    for u in range(G.n):
        sh = G.add_table_row(u)
        s = sum(int(w @ w[sh]) for w in words)
        want = t if u == 0 else (t - a)
        tot[s] = tot.get(s, 0) + 1
        if u == 0 and s != t * G.n: return False, 'zero shift'
        if (s - want) % 256: bad += 1
    return bad == 0, dict(bad=bad, dist={str(k): v for k, v in sorted(tot.items())})

def setup(G, cat):
    c = int(cat.max()) + 1
    N = intersection_counts2(G, cat, c)
    sizes = np.bincount(cat, minlength=c)
    # symmetrize N(u) (PAF only needs the symmetric part) and dedupe shift classes
    S = N + N.transpose(0, 2, 1)
    keys = {}
    for u in range(1, G.n):
        keys.setdefault(S[u].tobytes(), u)
    reps = np.array(sorted(keys.values()))
    return c, sizes, N[reps], reps

def search(G, cat, residues, ranks=(2, 4), max_pairs=6_000_000, label=''):
    c, sizes, Nrep, reps = setup(G, cat)
    masks = masks_ok_sum(sizes)
    if len(masks) == 0:
        print(f'[{label}] no admissible words', flush=True); return {}, None
    P = paf_vectors(masks, Nrep, c) % 256
    print(f'[{label}] |G|={G.n} cats={c} shift-classes={len(reps)} admissible words={len(masks)}', flush=True)
    found = {}
    # dedupe words by PAF vector
    uniq = {}
    for i in range(len(masks)):
        uniq.setdefault(P[i].tobytes(), i)
    U = np.array(list(uniq.values()), dtype=np.int64); PU = P[U]
    print(f'[{label}] distinct PAF vectors={len(U)}', flush=True)
    for t in ranks:
        if t == 2:
            for a in residues:
                tgt = (t - a) % 256
                for i in U:
                    z = ((tgt - P[i]) % 256).tobytes()
                    if z in uniq:
                        found[(t, a)] = [int(masks[i]), int(masks[uniq[z]])]; break
        if t == 4:
            L = len(U)
            if L * (L + 1) // 2 > max_pairs:
                print(f'[{label}] rank4 skipped ({L} distinct)'); continue
            pairs = {}
            for x in range(L):
                S = (PU[x][None, :] + PU[x:]) % 256
                for y in range(S.shape[0]):
                    pairs.setdefault(S[y].tobytes(), (U[x], U[x + y]))
            for a in residues:
                tgt = (t - a) % 256
                for k, (i, j) in pairs.items():
                    z = ((tgt - np.frombuffer(k, dtype=np.int64)) % 256).tobytes()
                    if z in pairs:
                        k2, l2 = pairs[z]
                        found[(t, a)] = [int(masks[i]), int(masks[j]), int(masks[k2]), int(masks[l2])]; break
    # best error report for missing
    return found, (c, masks, P, U)

if __name__ == '__main__':
    pass
