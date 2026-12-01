"""Search cyclotomic word systems for the mod-256 rank-2/4 inflation (rank2_step / rank4_step).

Group G = Z_a x Z_b (a, b distinct odd primes, or b = 1), |G| = p = ab = 1 mod 128.
Each word is constant on the cells (class_a(x), class_b(y)), where class_q(0) = 0 and
class_q(x) = 1 + (dlog_g(x) mod e_q) for x != 0 (cyclotomic classes of index e_q).
Conditions (mod 256): sum_k corr_k(u) = t - r for every u != 0, and every word sum = 1.
Every hit is re-checked directly over all shifts of G (not via the orbit reduction)."""
import itertools, json, sys
import numpy as np
from sympy import primitive_root, isprime

def classes(q, e):
    g = primitive_root(q); c = np.zeros(q, dtype=np.int64); x = 1
    for k in range(q - 1):
        c[x] = 1 + (k % e); x = x * g % q
    return c

def cellmap(a, ea, b, eb):
    ca = classes(a, ea) if a > 1 else np.zeros(1, dtype=np.int64)
    cb = classes(b, eb) if b > 1 else np.zeros(1, dtype=np.int64)
    nb = (eb + 1) if b > 1 else 1
    return (ca[:, None] * nb + cb[None, :]), (ea + 1) * nb

def corr_batch(W):
    F = np.fft.fft2(W)
    return np.rint(np.real(np.fft.ifft2(F * np.conj(F)))).astype(np.int64)

def direct_check(words, t, r):
    """words: list of (a,b) int arrays. Exact integer periodic autocorrelation, all shifts."""
    tot = sum(corr_batch(w[None].astype(float))[0] for w in words)
    a, b = words[0].shape
    ok0 = tot[0, 0] == t * a * b
    nz = (tot % 256).copy(); nz[0, 0] = (t - r) % 256
    ok = ok0 and np.all(nz == (t - r) % 256)
    sums = [int(w.sum()) % 256 for w in words]
    return bool(ok and all(s == 1 for s in sums))

def search(a, b, t, r, ea=2, eb=2, limit=1, maxwords=4096, seed=0):
    cm, ncell = cellmap(a, ea, b, eb)
    p = a * b
    # orbit representatives of shifts: one per cell
    reps = []
    for c in range(ncell):
        idx = np.argwhere(cm == c)
        if len(idx): reps.append(tuple(idx[0]))
    reps = [x for x in reps if x != (0, 0)]
    ri = tuple(np.array(reps).T)
    sizes = np.bincount(cm.ravel(), minlength=ncell)
    nm = 1 << ncell
    rng = np.random.default_rng(seed)
    if ncell <= 18:
        masks = np.arange(nm, dtype=object if ncell > 62 else np.int64)
        bits = ((masks[:, None] >> np.arange(ncell)) & 1)
    else:
        bits = rng.integers(0, 2, size=(1 << 18, ncell))
        masks = np.array([int(''.join(map(str, b[::-1])), 2) for b in bits], dtype=object)
    signs = 1 - 2 * bits
    S = signs @ sizes
    keep = (S % 256 == 1) | (S % 256 == 255)
    masks, signs, S = masks[keep], signs[keep], S[keep]
    signs = signs * np.where(S % 256 == 1, 1, -1)[:, None]
    if len(masks) > maxwords:
        sel = rng.choice(len(masks), maxwords, replace=False); masks, signs = masks[sel], signs[sel]
    if len(masks) == 0: return []
    V = []
    for i in range(0, len(signs), 1024):
        W = signs[i:i+1024][:, cm].astype(float)
        C = corr_batch(W)
        V.append(C[(slice(None),) + ri] % 256)
    V = np.concatenate(V)
    target = (t - r) % 256
    keyrow = lambda v: v.astype(np.uint8).tobytes()
    hits = []
    if t == 2:
        table = {}
        for i, v in enumerate(V): table.setdefault(keyrow(v), []).append(i)
        for i, v in enumerate(V):
            need = (target - v) % 256
            for j in table.get(keyrow(need), []):
                hits.append((i, j)); break
            if len(hits) >= limit: break
        combos = hits
    else:
        n = len(V)
        if n > 2000:
            sel = rng.choice(n, 2000, replace=False); V2 = V[sel]; base = sel
        else:
            V2 = V; base = np.arange(n)
        m = len(V2)
        P = (V2[:, None, :] + V2[None, :, :]) % 256
        table = {}
        for i in range(m):
            for j in range(i, m):
                table.setdefault(P[i, j].astype(np.uint8).tobytes(), (i, j))
        combos = []
        for (i, j) in list(table.values()):
            need = (target - P[i, j]) % 256
            kl = table.get(need.astype(np.uint8).tobytes())
            if kl:
                combos.append((base[i], base[j], base[kl[0]], base[kl[1]]))
                if len(combos) >= limit: break
    out = []
    for cmb in combos:
        words = [signs[k][cm] for k in cmb]
        if direct_check(words, t, r):
            out.append({'a': a, 'b': b, 'ea': ea, 'eb': eb, 't': t, 'residue': r, 'p': p,
                        'masks': [int(masks[k]) for k in cmb],
                        'words': [''.join('+' if v == 1 else '-' for v in w.ravel()) for w in words]})
    return out

if __name__ == '__main__':
    a, b, t, r = map(int, sys.argv[1:5]); ea = int(sys.argv[5]) if len(sys.argv) > 5 else 2
    eb = int(sys.argv[6]) if len(sys.argv) > 6 else 2
    res = search(a, b, t, r, ea, eb)
    print(json.dumps([{k: v for k, v in x.items() if k != 'words'} for x in res]))
