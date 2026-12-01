"""Two-circulant amicable pair for p=513, G=F_27 x F_19 (b=19): t=14=2*7.
M=[[A,B],[-B*,A*]], N=[[C,E],[E*,-C*]] over Z[Z_7].
Need MM^T + 19 NN^T = 212 I and MN^T = NM^T, with per-row types
X (M,N=+-1) x10, Y2 (M=+-2,N=0) x3, Y0 (M=N=0) x1.
Exhaustive MITM over the (A,C) and (B,E) halves (7^7 each).  Usage: pair513.py out.json"""
import itertools as it, json, sys
from collections import defaultdict
import numpy as np
n = 7; BB = 19; TARGET = 212
opts = [(1, 1), (1, -1), (-1, 1), (-1, -1), (2, 0), (-2, 0), (0, 0)]
def corr(u, v, s): return sum(u[i] * v[(i + s) % n] for i in range(n))
def key(A, C):
    P = [corr(A, A, s) + BB * corr(C, C, s) for s in range(4)]
    Q = [corr(A, C, s) - corr(C, A, s) for s in range(1, 4)]
    nx = sum(1 for v in C if v); ny = sum(1 for v in A if abs(v) == 2)
    return tuple(P), tuple(Q), nx, ny
tab = defaultdict(list)
for w in it.product(range(7), repeat=n):
    A = [opts[i][0] for i in w]; C = [opts[i][1] for i in w]
    tab[key(A, C)].append(w)
print('classes', len(tab), flush=True)
sols = []
for (P, Q, nx, ny), L in tab.items():
    k2 = (TARGET - P[0],) + tuple(-x for x in P[1:]); q2 = tuple(-x for x in Q)
    nx2, ny2 = 10 - nx, 3 - ny
    if nx2 < 0 or ny2 < 0 or nx2 + ny2 > 7: continue
    L2 = tab.get((k2, q2, nx2, ny2))
    if L2: sols.append((L[0], L2[0], len(L), len(L2)))
print('solution class pairs', len(sols), 'total', sum(a * b for _, _, a, b in sols))
def circ(x): return np.array([[x[(j - i) % n] for j in range(n)] for i in range(n)])
def star(x): return [x[(-i) % n] for i in range(n)]
def blk(A, B): return np.block([[circ(A), circ(B)], [-circ(star(B)), circ(star(A))]])
def blkN(C, E): return np.block([[circ(C), circ(E)], [circ(star(E)), -circ(star(C))]])
if sols:
    w1, w2, _, _ = sols[0]
    A = [opts[i][0] for i in w1]; C = [opts[i][1] for i in w1]
    B = [opts[i][0] for i in w2]; E = [opts[i][1] for i in w2]
    M = blk(A, B); N = blkN(C, E)
    G = M @ M.T + BB * N @ N.T
    print('Gram ok', np.array_equal(G, TARGET * np.eye(14, dtype=int)), 'sym', np.array_equal(M @ N.T, N @ M.T))
    print('M', M.tolist()); print('N', N.tolist())
    json.dump(dict(t=14, p=513, a=27, b=19, x=10, y=3, M=M.tolist(), N=N.tolist(), A=A, B=B, C=C, E=E,
                   nsolclasses=len(sols), allsols=[(list(a), list(b)) for a, b, _, _ in sols[:200]]), open(sys.argv[1], 'w'))
