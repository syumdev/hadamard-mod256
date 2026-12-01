# Exhaustive scan: cyclic GS on Z_167, words constant on orbits of the unique nontrivial odd-order
# multiplier subgroup H = squares (order 83). Orbits: {0}, QR, NQR. 3 bits/word, 12 bits total.
import itertools
q=167
QR={(x*x)%q for x in range(1,q)}
def word(b):
    return [ (-1 if b[0] else 1) if x==0 else ((-1 if b[1] else 1) if x in QR else (-1 if b[2] else 1)) for x in range(q)]
def paf(w,u): return sum(w[x]*w[(x+u)%q] for x in range(q))
W=[word(b) for b in itertools.product([0,1],repeat=3)]
P=[[paf(w,u) for u in range(1,q)] for w in W]
for p in P: assert len(set(p))==1  # constant on all nonzero shifts (H-orbits + symmetry)
vals=[p[0] for p in P]
print("single-word PAF values:",vals)
hits=[c for c in itertools.product(range(8),repeat=4) if sum(vals[i] for i in c)%256==0]
print("hits:",hits)
