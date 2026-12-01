"""Doubling step: given an amicable pair (M1, N1) of order t1 with x1, y1, set K = H2 (x) M1, N = H2 (x) N1
(order 2 t1, x = 2 x1, K K^T = 2(x1+4y1) I).  Find a signed permutation E supported on zero cells of K with
K E^T + E K^T = 0 and E N^T symmetric; then M = K + 2E has M M^T = (2x1+8y1+4) I, M N^T = N M^T,
x = 2x1, y = 2y1 + 1.  SAT encoding (satlib).  Usage: satE.py pair.json out.cnf"""
import sys, json, numpy as np
import satlib as S
d=json.load(open(sys.argv[1])); M1=np.array(d['M']); N1=np.array(d['N'])
H2=np.array([[1,1],[1,-1]])
if len(sys.argv)>3 and sys.argv[3]=='alt': H2=np.array([[1,1],[-1,1]])
K=np.kron(H2,M1); N=np.kron(H2,N1); t=len(K)
cells=[(i,j) for i in range(t) for j in range(t) if K[i,j]==0]
e={c:S.new() for c in cells}; sg={c:S.new() for c in cells}
for i in range(t): S.exactly([e[c] for c in cells if c[0]==i],1)
for j in range(t): S.exactly([e[c] for c in cells if c[1]==j],1)
def term(coef,c):  # value coef * E_c
    m=abs(int(coef)); l=sg[c] if coef>0 else -sg[c]
    return (m,l,e[c])
for i in range(t):
    for k in range(i,t):
        # (K E^T + E K^T)_{ik} = sum_j K_ij E_kj + E_ij K_kj = 0
        tm=[term(K[i,j],(k,j)) for j in range(t) if K[i,j] and (k,j) in e]+[term(K[k,j],(i,j)) for j in range(t) if K[k,j] and (i,j) in e]
        if tm: S.equation(tm)
        if k>i:
            # (E N^T)_{ik} - (E N^T)_{ki} = sum_j E_ij N_kj - E_kj N_ij = 0
            tm=[term(N[k,j],(i,j)) for j in range(t) if N[k,j] and (i,j) in e]+[term(-N[i,j],(k,j)) for j in range(t) if N[i,j] and (k,j) in e]
            if tm: S.equation(tm)
S.write(sys.argv[2])
json.dump(dict(K=K.tolist(),N=N.tolist(),e={f'{i},{j}':v for (i,j),v in e.items()},sg={f'{i},{j}':v for (i,j),v in sg.items()}),open(sys.argv[2]+'.map.json','w'))
