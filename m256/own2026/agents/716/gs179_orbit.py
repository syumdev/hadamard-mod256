"""Exhaustive check of plain cyclic GS on Z_179 with words constant on orbits of H=<g^2> (order 89,
the only nontrivial odd-order subgroup of Z_179^*): orbits {0}, QR, NQR -> 3 bits/word, 2^12 total.
Condition: combined PAF == 0 (mod 256) at every nonzero shift."""
import itertools, numpy as np
p=179; Q={x*x%p for x in range(1,p)}
orb=[[0],sorted(Q),sorted(set(range(1,p))-Q)]
W=[]
for s in itertools.product([1,-1],repeat=3):
    w=np.zeros(p,dtype=np.int64)
    for v,o in zip(s,orb): w[o]=v
    W.append(w)
paf=[np.array([int(w@np.roll(w,-u)) for u in range(1,p)]) for w in W]
hits=0
for c in itertools.combinations_with_replacement(range(8),4):
    T=sum(paf[i] for i in c)
    if np.all(T%256==0): hits+=1
print("Z_179, |H|=89: hits =",hits)
