"""Orbit-partition words on cyclic groups (fresh implementation, no archive data).

A *scheme* is a tuple of (q, e) with distinct odd primes q and e | q-1.  The group is
Z_m, m = prod q, identified with prod Z_q by CRT.  On Z_q the category of x is 0 for
x = 0 and 1 + (i mod e) for x = g^i, g the smallest primitive root (sympy).  The
category on Z_m is the mixed-radix combination in the listed factor order:
    cat(x) = (((c_1(x mod q_1))*(e_2+1) + c_2(x mod q_2)) * ... ).
A mask m (bit k set = entry -1 on category k) defines the binary word
    w(x) = 1 - 2*((m >> cat(x)) & 1).
Periodic autocorrelation at shift u depends only on the category of u (multiplying by an
element of the index-e subgroup permutes each factor's categories trivially), so

    C_w(u) = v^T T_u v,   T_u[i,j] = #{x : cat(x)=i, cat(x+u)=j},

with T_u the Kronecker product of the factor tables.  Every candidate produced from this
formula is later re-checked at *every* actual shift (exact_check) and then as a full
matrix by mhcheck.
"""
from __future__ import annotations

import itertools as it
from functools import lru_cache

import numpy as np
import sympy as sp

M = 256


@lru_cache(maxsize=None)
def factor_cats(q: int, e: int) -> np.ndarray:
    if not sp.isprime(q) or (q - 1) % e:
        raise ValueError(f"need prime q and e | q-1, got {q},{e}")
    g = int(sp.primitive_root(q))
    c = np.zeros(q, dtype=np.int64)
    x = 1
    for i in range(q - 1):
        c[x] = 1 + i % e
        x = x * g % q
    c.setflags(write=False)
    return c


@lru_cache(maxsize=None)
def factor_tables(q: int, e: int) -> np.ndarray:
    """T[k] for k = 0..e: joint table at a representative shift of category k."""
    c = factor_cats(q, e)
    reps = [0] + [int(np.flatnonzero(c == k)[0]) for k in range(1, e + 1)]
    T = np.array([np.bincount((e + 1) * c + np.roll(c, -u), minlength=(e + 1) ** 2).reshape(e + 1, e + 1)
                  for u in reps], dtype=np.int64)
    T.setflags(write=False)
    return T


def scheme_size(scheme) -> int:
    return int(np.prod([q for q, _ in scheme]))


def ncat(scheme) -> int:
    return int(np.prod([e + 1 for _, e in scheme]))


def cats(scheme) -> np.ndarray:
    m = scheme_size(scheme)
    x = np.arange(m)
    c = np.zeros(m, dtype=np.int64)
    for q, e in scheme:
        c = c * (e + 1) + factor_cats(q, e)[x % q]
    return c


def counts(scheme) -> np.ndarray:
    w = np.array([1], dtype=np.int64)
    for q, e in scheme:
        w = np.kron(w, np.bincount(factor_cats(q, e), minlength=e + 1))
    return w


def shift_tables(scheme):
    """Tables for every nonzero shift category, deduplicated by symmetry C(u)=C(-u)."""
    idx = list(it.product(*[range(e + 1) for _, e in scheme]))[1:]
    out, seen, size = [], set(), []
    sizes = counts(scheme)
    for flat, combo in enumerate(idx, 1):
        T = np.array([[1]], dtype=np.int64)
        for (q, e), k in zip(scheme, combo):
            T = np.kron(T, factor_tables(q, e)[k])
        S = T + T.T  # C(u)=C(-u); symmetrised table gives 2*C
        key = S.tobytes()
        if key in seen:
            continue
        seen.add(key)
        out.append(T)
        size.append(int(sizes[flat]))
    return np.array(out, dtype=np.int64)


def mask_vectors(nc: int, fix_zero: bool):
    masks = np.arange(1 << nc, dtype=np.int64)
    if fix_zero:
        masks = masks[(masks & 1) == 0]
    V = 1 - 2 * ((masks[:, None] >> np.arange(nc)) & 1)
    return masks, V


def signatures(scheme, fix_zero=True):
    """masks, row sums, exact correlation per distinct nonzero shift class."""
    T = shift_tables(scheme)
    masks, V = mask_vectors(ncat(scheme), fix_zero)
    r = V @ counts(scheme)
    corr = np.einsum("mi,kij,mj->mk", V, T, V, optimize=True)
    return masks, r, corr


def words(scheme, masks) -> np.ndarray:
    c = cats(scheme)
    return 1 - 2 * ((np.asarray(masks, dtype=np.int64)[:, None] >> c[None, :]) & 1)


def exact_check(W: np.ndarray, target_mod=M, expect=None):
    """Exact combined periodic autocorrelation at every nonzero shift (big-int popcount).
    Returns sorted distinct values; raises if any is not == expect (mod target_mod)."""
    W = np.asarray(W)
    k, L = W.shape
    ints = [int.from_bytes(np.packbits(w < 0, bitorder="little").tobytes(), "little") for w in W]
    full = (1 << L) - 1
    vals = set()
    for t in range(1, L):
        s = 0
        for x in ints:
            y = ((x >> t) | (x << (L - t))) & full
            s += L - 2 * (x ^ y).bit_count()
        vals.add(s)
        if expect is not None and (s - expect) % target_mod:
            raise ValueError(f"shift {t}: combined correlation {s} != {expect} mod {target_mod}")
    return sorted(vals)


def mitm4(sig: np.ndarray, target: np.ndarray, mod: int, max_pairs: int = 12_000_000):
    """Find i<=j, k<=l with sig_i+sig_j+sig_k+sig_l == target (mod) coordinatewise.
    Exhaustive over all pairs of the given signature list if S(S+1)/2 <= max_pairs.
    Returns (i,j,k,l) or None; raises OverflowError if the bound is exceeded."""
    sig = np.asarray(sig, dtype=np.int64) % mod
    S, d = sig.shape
    npairs = S * (S + 1) // 2
    if npairs > max_pairs:
        raise OverflowError(f"{npairs} pairs exceed bound {max_pairs}")
    dt = np.uint8 if mod <= 256 else np.uint16
    i, j = np.triu_indices(S)
    P = ((sig[i] + sig[j]) % mod).astype(dt)
    Q = ((target[None, :] - sig[i] - sig[j]) % mod).astype(dt)
    vt = np.dtype((np.void, P.itemsize * d))
    kp = np.ascontiguousarray(P).view(vt).ravel()
    kq = np.ascontiguousarray(Q).view(vt).ravel()
    order = np.argsort(kp, kind="stable")
    ks = kp[order]
    loc = np.searchsorted(ks, kq)
    locc = np.minimum(loc, len(ks) - 1)
    hit = np.flatnonzero(ks[locc] == kq)
    if not len(hit):
        return None
    a = int(hit[0])
    b = int(order[locc[a]])
    return int(i[a]), int(j[a]), int(i[b]), int(j[b])
