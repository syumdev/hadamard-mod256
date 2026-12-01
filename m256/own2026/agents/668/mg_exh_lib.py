"""Exhaustive small-orbit multigroup GS search for n=668 (Lean GSCheck.checkGSN 256 668).
Groups Z_{m_a}, sum m_a = 167. Each group's four words are constant on orbits of a multiplier
subgroup H <= (Z/m)^*. P1: combined PAF of group a == 4 m_a - 668 (mod 256) at nonzero shifts.
P2: r_ai - r_bi == const_ab (mod 256). P3: sum_i (r_ai + r_bi) + 4(167 - m_a - m_b) == 0 (mod 256).
Stage 1 (this file): per (m,H) compute the set of achievable row-sum 4-tuples (abs, sorted) of
P1-solutions, exhaustively via meet-in-the-middle. Output: groups.jsonl.  No external data read.
"""
import sys, json, itertools as it, math
import numpy as np
L = 167; M = 256; 
def units(m): return [x for x in range(1, m) if math.gcd(x, m) == 1] if m > 1 else [0]
def subgroups(m):
    U = units(m); subs = set()
    for a in U:
        for b in U:
            H = {1 % m}; frontier = [1 % m]
            while frontier:
                y = frontier.pop()
                for g in (a, b):
                    z = (y * g) % m
                    if z not in H: H.add(z); frontier.append(z)
            subs.add(frozenset(H))
    return subs
def orbits(m, H):
    seen = set(); orbs = []
    for x in range(m):
        if x in seen: continue
        o = sorted({(x * h) % m for h in H}); seen |= set(o); orbs.append(o)
    return orbs
