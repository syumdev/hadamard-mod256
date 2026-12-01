"""Rank-2/4, dyadic rank-8 and two-step chain inflation of exact Paley seeds.

Mathematics: Round 6 README / UNIVERSAL256_PROOF.md 5.3 (Lemma 4).  A seed H of order s with a
t x t exact Hadamard corner, p == 1 (mod 128), p = a*b with a, b odd prime powers, and a patch
K of order tp built from 9-category quadratic-character masks on F_a x F_b gives order
N = s + t(p-1).  Local conditions (checked here through the addendum's class-count tables, then
re-checked on every actual group shift by the reconstruction code, then as a full matrix by
mhcheck):
  rank 2/4 : common word sum r in {1,129} (mod 256), sum of the t correlation vectors == t - s;
  dyadic 8 : sums of W,V,Z in {1,129}, V,Z symmetric with equal sums, 4C_W + 3C_V + C_Z == 8 - s.
Seeds: Paley I (s-1 prime, == 3 mod 4) or Paley II (s/2-1 prime, == 1 mod 4); classical rules.
A t <= 4 corner always exists in an exact Hadamard matrix of order >= 4 (Round 6 README); a
t = 8 corner is searched explicitly during reconstruction and may be missing (then the next
candidate is tried).

The local catalog routines (table, catalog, pair_find, dyadic_find, seed) are imported from the
addendum's rediscover.py, copied unchanged into archived/rediscover.py (sha256 recorded in
archived/PROVENANCE.txt).  This module only changes the enumeration order: it yields *every*
(t, p, a, b) hit within the bounds instead of returning the first.
"""
from __future__ import annotations

import sys
import time
from pathlib import Path

import sympy as sp

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "archived"))
import rediscover as rd  # noqa: E402

M = 256


def prime_power(q):
    return len(sp.factorint(q)) == 1


def factorizations(p):
    for a in sp.divisors(p):
        b = p // a
        if a < 3 or a > b or not prime_power(a) or not prime_power(b):
            continue
        if a > 27 and not sp.isprime(a) or b > 27 and not sp.isprime(b):
            continue  # reconstruction implements F_q for primes and q in {9, 25, 27} only
        if not sp.isprime(a) and a not in (9, 25, 27) or not sp.isprime(b) and b not in (9, 25, 27):
            continue
        yield int(a), int(b)


_cat = {}


def cat(a, b):
    if (a, b) not in _cat:
        _cat[(a, b)] = rd.catalog(a, b)
    return _cat[(a, b)]


def step_for(residue, t, a, b):
    """A local patch (rank t) on F_a x F_b for seeds of the given residue, or None."""
    D, S = cat(a, b)
    target = (t - residue) % M
    if t <= 4:
        hit = rd.pair_find(D, t, target)
        if hit:
            masks, rs = hit
            return dict(p=a * b, a=a, b=b, t=t, residue=residue, masks=[int(x) for x in masks], r=int(rs[0]))
    else:
        hit = rd.dyadic_find(D, S, t // 2, target)
        if hit:
            masks, rs = hit
            return dict(p=a * b, a=a, b=b, t=t, h=t // 2, residue=residue, masks=[int(x) for x in masks],
                        row_sums=[int(x) for x in rs], kind="dyadic")
    return None


def one_step(N, ts=(2, 4, 8), log=print):
    for t in ts:
        for p in range(129, (N - 4) // t + 2, 128):
            s = N - t * (p - 1)
            typ = rd.seed(s)
            if not typ:
                continue
            for a, b in factorizations(p):
                st = step_for(s % M, t, a, b)
                if st:
                    yield dict(order=N, family="dyadic rank-8 inflation" if t == 8 else "rank-2/4 inflation",
                               s=s, seed=list(typ), steps=[st])


def two_step(N, ts=(4, 8), pmax=4609, log=print):
    """N = s + t1(p1-1) + t2(p2-1), Paley seed s; t2 <= t1 so the second corner can come from
    the first patch."""
    res = N % M
    steps = []
    for t in ts:
        for p in range(129, min(pmax, N // t) + 1, 128):
            for a, b in factorizations(p):
                st = step_for(res, t, a, b)
                if st:
                    steps.append(st)
                    break
    for s1 in steps:
        for s2 in steps:
            if s2["t"] > s1["t"]:
                continue
            s = N - s1["t"] * (s1["p"] - 1) - s2["t"] * (s2["p"] - 1)
            if s < 4:
                continue
            typ = rd.seed(s)
            if typ:
                yield dict(order=N, family="iterated inflation", s=s, seed=list(typ), steps=[s1, s2])


def discover(N, budget, chains=True, log=print):
    """Yield candidates in a fixed documented order: one-step (t=2,4,8 by increasing p), then
    two-step chains.  The caller reconstructs each and stops at the first full pass."""
    t0 = time.monotonic()
    for c in one_step(N, log=log):
        yield c
        if time.monotonic() - t0 > budget:
            return
    if chains:
        for c in two_step(N, log=log):
            yield c
            if time.monotonic() - t0 > budget:
                return
