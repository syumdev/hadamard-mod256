"""Multigroup Goethals-Seidel search (fresh reimplementation from the construction equations).

Family (UNIVERSAL256_PROOF.md 5.1; Round 1 README): L = sum of copies of local cyclic groups
Z_{m_a}; each copy carries four binary words with row sums r_a (a 4-vector) and combined
autocorrelation C_a.  Sufficient conditions mod 256, for all distinct copies a, b:
  (1) C_a(u) == 4(m_a - L)                       for every nonzero shift u,
  (2) r_a - r_b is a constant vector,
  (3) sum(r_a) + sum(r_b) + 4(L - m_a - m_b) == 0.
Substituting u_a = r_a - m_a*1 (mod 256), (2)+(3) hold whenever
  (K) all u_a coincide up to adding a multiple of 64*(1,1,1,1), and sum(u_a) == -2L (mod 128).
(Proof: (2) gives r_a-r_b = (m_a-m_b+64j)1; then sum r_a + sum r_b = sum u_a + sum u_b
 + 4(m_a+m_b) == 2 sum u_a + 4(m_a+m_b) (mod 256) since 4*64j == 0; and 2 sum u_a == -4L.)
For >= 3 copies the conditions are also necessary; for 1-2 copies they are only sufficient.

Each word may be negated (r -> -r, so u -> -u - 2m) and the four words permuted, without
changing (1).  A *key* is the translation-minimal sorted u-vector of a representative that
satisfies the sum condition; two local quadruples are compatible iff they share a key.

Search: per scheme (groups.py; primes with e | q-1, and two-prime CRT products) with at most
MAX_CAT categories, all zero-sign-fixed masks; pair correlation sums are matched by their
shape (vector minus first coordinate) so that the 4-sum is constant; every constant c gives
L == m - c/4 (mod 64).  Then for target L an unbounded coin problem sum count_m * m = L is
solved inside each key class.  Caps (pairs per shape class, quadruples per scheme) are
recorded; hitting a cap makes a negative result inconclusive.
"""
from __future__ import annotations

import itertools as it
import time

import numpy as np
import sympy as sp

from groups import M, exact_check, ncat, scheme_size, signatures, words

NEG = np.array(list(it.product([0, 1], repeat=4)), dtype=np.int64)  # 16 negation patterns
SHIFT = np.array([0, 64, 128, 192], dtype=np.int64)


def local_quads(sch, quad_cap=400_000):
    """All distinct (c, r1..r4 mod 256, mask idx) local quadruples with constant combined
    nonzero-shift correlation c (mod 256).  Returns (masks, r_exact, quads[Q,5], idx[Q,4], capped)."""
    masks, r, corr = signatures(sch, fix_zero=True)
    sig = corr % M
    key = np.concatenate([(r % M)[:, None], sig], axis=1)
    _, ind = np.unique(key, axis=0, return_index=True)
    masks, r, sig = masks[ind], r[ind], sig[ind]
    S, d = sig.shape
    i, j = np.triu_indices(S)
    P = (sig[i] + sig[j]) % M
    base = P[:, 0]
    shape = (P - base[:, None]) % M
    # dedupe pairs by (shape, base, r_i mod 256, r_j mod 256)
    ri, rj = r[i] % M, r[j] % M
    rec = np.concatenate([shape, base[:, None], np.minimum(ri, rj)[:, None], np.maximum(ri, rj)[:, None]], axis=1)
    _, keep = np.unique(rec, axis=0, return_index=True)
    i, j, base, shape = i[keep], j[keep], base[keep], shape[keep]
    vt = np.dtype((np.void, d))
    ks = np.ascontiguousarray(shape.astype(np.uint8)).view(vt).ravel()
    kn = np.ascontiguousarray(((-shape) % M).astype(np.uint8)).view(vt).ravel()
    order = np.argsort(ks, kind="stable")
    ks_sorted = ks[order]
    uniq, start, cnt = np.unique(ks_sorted, return_index=True, return_counts=True)
    pos = {u.tobytes(): (s, c) for u, s, c in zip(uniq, start, cnt)}
    out_q, out_i, capped, total = [], [], False, 0
    for u, s, c in zip(uniq, start, cnt):
        A = order[s:s + c]
        neg = kn[A[0]].tobytes()
        if neg not in pos or neg < u.tobytes():
            continue  # each unordered class pair once
        s2, c2 = pos[neg]
        B = order[s2:s2 + c2]
        if total + len(A) * len(B) > quad_cap:
            capped = True
            take = max(1, (quad_cap - total) // max(1, len(B)))
            A = A[:take]
        aa, bb = np.repeat(A, len(B)), np.tile(B, len(A))
        q = np.stack([(base[aa] + base[bb]) % M, r[i[aa]] % M, r[j[aa]] % M, r[i[bb]] % M, r[j[bb]] % M], axis=1)
        out_q.append(q.astype(np.uint8))  # only residues mod 256 are needed for keys
        out_i.append(np.stack([i[aa], j[aa], i[bb], j[bb]], axis=1).astype(np.int16))
        total += len(aa)
        if total >= quad_cap:
            capped = True
            break
    if not out_q:
        return masks, r, np.zeros((0, 5), np.uint8), np.zeros((0, 4), np.int16), capped
    return masks, r, np.concatenate(out_q), np.concatenate(out_i), capped


def keys_for(quads, m, lam):
    """For quadruples whose constant gives L == lam (mod 64): all valid keys.
    Returns (key uint32[K], quad index[K], neg pattern[K])."""
    quads = quads.astype(np.int64)
    c = quads[:, 0]
    sel = np.flatnonzero(((m - c // 4) - lam) % 64 == 0)
    if not len(sel):
        return np.zeros(0, np.uint32), np.zeros(0, np.int64), np.zeros(0, np.int64)
    u = (quads[sel, 1:] - m) % M                                  # Q x 4
    U = np.where(NEG[None, :, :] == 1, (-u[:, None, :] - 2 * m), u[:, None, :]) % M  # Q x 16 x 4
    ok = (U.sum(axis=2) + 2 * lam) % 128 == 0
    qi, ni = np.nonzero(ok)
    V = U[qi, ni]                                                 # K x 4
    T = np.sort((V[:, None, :] + SHIFT[None, :, None]) % M, axis=2)  # K x 4 x 4
    code = (T[:, :, 0] << 24) | (T[:, :, 1] << 16) | (T[:, :, 2] << 8) | T[:, :, 3]
    return code.min(axis=1).astype(np.uint32), sel[qi], ni


def group_schemes(L, max_cat=9, max_m=None, min_m=3, max_cat_prime=11):
    """Candidate local schemes with size <= L: primes with <= max_cat_prime categories,
    two-prime CRT products with <= max_cat categories."""
    max_m = L if max_m is None else min(max_m, L)
    out = []
    for q in sp.primerange(3, max_m + 1):
        for e in sp.divisors(q - 1):
            if e + 1 <= max_cat_prime:
                out.append(((int(q), int(e)),))
    ps = list(sp.primerange(3, max_m // 3 + 1))
    for a_i, a in enumerate(ps):
        for b in ps[a_i + 1:]:
            if a * b > max_m:
                break
            for e in sp.divisors(a - 1):
                for f in sp.divisors(b - 1):
                    if (e + 1) * (f + 1) <= max_cat:
                        out.append(((int(a), int(e)), (int(b), int(f))))
    return [s for s in out if scheme_size(s) >= min_m]


def coin(ms, L):
    """Unbounded coin problem: nonnegative counts with sum c_m * m = L, fewest distinct parts first.
    Returns dict m->count or None."""
    ms = sorted(set(int(x) for x in ms if x <= L))
    for m in ms:
        if L % m == 0:
            return {m: L // m}
    if len(ms) < 2:
        return None
    reach = np.zeros(L + 1, dtype=np.int32) - 1  # last coin used
    reach[0] = 0
    for m in ms:
        for x in range(m, L + 1):
            if reach[x] < 0 and reach[x - m] >= 0:
                reach[x] = m
    if reach[L] < 0:
        return None
    out, x = {}, L
    while x:
        m = int(reach[x])
        out[m] = out.get(m, 0) + 1
        x -= m
    return out


class Catalog:
    def __init__(self, quad_cap=400_000, log=print):
        self.cache = {}
        self.quad_cap = quad_cap
        self.log = log
        self.stats = dict(schemes=0, capped=0, seconds=0.0)

    def get(self, sch):
        if sch not in self.cache:
            t = time.monotonic()
            self.cache[sch] = local_quads(sch, self.quad_cap)
            self.stats["schemes"] += 1
            self.stats["capped"] += int(self.cache[sch][4])
            self.stats["seconds"] += time.monotonic() - t
        return self.cache[sch]


def discover(n, budget, catalog=None, max_cat=9, max_m=None, quad_cap=400_000, max_cat_prime=11, log=print):
    if n % 4:
        return None
    L = n // 4
    lam = L % 64
    cat = catalog or Catalog(quad_cap, log)
    t0 = time.monotonic()
    allk, alls, allq, alln = [], [], [], []
    schemes = group_schemes(L, max_cat, max_m, max_cat_prime=max_cat_prime)
    done = 0
    timed_out = False
    for si, sch in enumerate(schemes):
        if time.monotonic() - t0 > budget:
            timed_out = True
            break
        masks, r, quads, qidx, capped = cat.get(sch)
        k, qi, ni = keys_for(quads, scheme_size(sch), lam)
        if len(k):
            uk, first = np.unique(k, return_index=True)
            allk.append(uk)
            alls.append(np.full(len(uk), si))
            allq.append(qi[first])
            alln.append(ni[first])
        done += 1
    if not allk:
        return dict(order=n, family="multigroup GS", result=None, schemes_scanned=done, schemes_total=len(schemes),
                    timed_out=timed_out, catalog=cat.stats)
    K = np.concatenate(allk); S = np.concatenate(alls); Qi = np.concatenate(allq); Ni = np.concatenate(alln)
    order = np.lexsort((S, K))
    K, S, Qi, Ni = K[order], S[order], Qi[order], Ni[order]
    uk, start, cnt = np.unique(K, return_index=True, return_counts=True)
    sizes = np.array([scheme_size(s) for s in schemes])
    # cheap first pass: single scheme dividing L, then multi-size classes
    cand = []
    for key, s, c in zip(uk, start, cnt):
        ms = sizes[S[s:s + c]]
        if (L % ms == 0).any() or len(set(ms.tolist())) >= 2:
            cand.append((0 if (L % ms == 0).any() else 1, int(c), int(key), int(s), int(c)))
    cand.sort()
    for _, _, key, s, c in cand:
        if time.monotonic() - t0 > budget:
            timed_out = True
            break
        members = list(range(s, s + c))
        ms = {}
        for x in members:
            ms.setdefault(int(sizes[S[x]]), x)
        sol = coin(ms.keys(), L)
        if sol is None:
            continue
        groups = []
        for m, count in sorted(sol.items()):
            x = ms[m]
            sch = schemes[S[x]]
            masks, r, quads, qidx, _ = cat.get(sch)
            idx = qidx[Qi[x]]
            neg = NEG[Ni[x]]
            mk = [int(masks[t]) for t in idx]
            full = (1 << ncat(sch)) - 1
            mk = [mm ^ full if g else mm for mm, g in zip(mk, neg)]
            W = words(sch, mk)
            rs = W.sum(axis=1)
            u = (rs - scheme_size(sch)) % M
            # order words by the canonical key orientation: sort u after the translation used
            best = None
            for sh in SHIFT:
                perm = np.argsort((u + sh) % M, kind="stable")
                tup = tuple(((u + sh) % M)[perm])
                if best is None or tup < best[0]:
                    best = (tup, perm)
            perm = best[1]
            groups.append(dict(scheme=[list(z) for z in sch], m=int(scheme_size(sch)), count=int(count),
                               masks=[mk[p] for p in perm]))
        cert = dict(order=n, family="multigroup GS", groups=groups, key=int(key))
        check_local(cert)
        cert.update(schemes_scanned=done, schemes_total=len(schemes), catalog=dict(cat.stats))
        return cert
    return dict(order=n, family="multigroup GS", result=None, schemes_scanned=done, schemes_total=len(schemes),
                timed_out=timed_out, catalog=dict(cat.stats))


def check_local(cert):
    """Exact local re-check of (1)-(3) on the actual words, every shift and every copy pair."""
    n = cert["order"]; L = n // 4
    R = []
    if sum(g["m"] * g["count"] for g in cert["groups"]) != L:
        raise ValueError("sizes")
    for g in cert["groups"]:
        sch = tuple(tuple(z) for z in g["scheme"])
        W = words(sch, g["masks"])
        exact_check(W, M, expect=4 * (g["m"] - L))
        R += [(g["m"], W.sum(axis=1))] * g["count"]
    for a in range(len(R)):
        for b in range(a):
            (ma, ra), (mb, rb) = R[a], R[b]
            v = (ra - rb) % M
            if not np.all(v == v[0]):
                raise ValueError("row-sum difference not constant")
            if (int(ra.sum() + rb.sum()) + 4 * (L - ma - mb)) % M:
                raise ValueError("cross Gram condition")
    return True
