"""Kronecker-sum ansatz, t=32, x=4, y=11:  N = H4 (x) I8,  M = A (x) I8 + 2 sum_k B_k (x) Q_k,
Q_k signed-Pauli strings on 3 qubits (8x8 signed perms, zero diagonal, distinct X-parts -> disjoint supports),
B_k in W(4, w_k) with sum w_k = 11.  Sufficient conditions (each cross term vanishing separately):
 AA^T=4I, AH^T sym;  B_k H^T has the symmetry type s_k of Q_k;  B_k A^T = -s_k A B_k^T;
 B_i B_j^T = -s_ij B_j B_i^T where Q_j Q_i^T = s_ij Q_i Q_j^T ... (we use exact matrix identities)."""
import numpy as np, itertools as it, json, sys
H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]); I4=np.eye(4,dtype=int)
W={w:[] for w in (1,2,3,4)}
for v in it.product([1,-1,0],repeat=16):
    X=np.array(v).reshape(4,4); r=(X!=0).sum(1)
    if np.all(r==r[0]) and r[0]>0 and np.array_equal(X@X.T,r[0]*I4): W[int(r[0])].append(X)
print({w:len(v) for w,v in W.items()},flush=True)
def typ(X): return 1 if np.array_equal(X,X.T) else (-1 if np.array_equal(X,-X.T) else 0)
As=[A for A in W[4] if typ(A@H.T)==1]
X2=np.array([[0,1],[1,0]]); Z2=np.diag([1,-1]); I2=np.eye(2,dtype=int); Y2=X2@Z2
P={'I':I2,'X':X2,'Z':Z2,'Y':Y2}
paulis=[]
for s in it.product('IXZY',repeat=3):
    if all(c in 'IZ' for c in s): continue  # need nonzero X part (zero diagonal)
    Q=np.kron(np.kron(P[s[0]],P[s[1]]),P[s[2]]); paulis.append((''.join(s),Q))
xpart=lambda s: tuple(c in 'XY' for c in s)
parts=[(4,4,3),(4,4,2,1),(4,3,3,1),(3,3,3,2),(4,4,1,1,1),(4,3,2,1,1),(3,3,3,1,1),(4,2,2,2,1),(3,3,2,2,1),(4,3,2,2),(3,2,2,2,2),(4,4,1,1,1)]
found=None
for part in sorted(set(parts)):
    k=len(part)
    # choose k paulis with distinct x-parts; canonical: choose x-parts combos, then Z/Y variants
    xs=sorted(set(xpart(s) for s,_ in paulis))
    for xc in it.combinations(xs,k):
        opts=[[(s,Q) for s,Q in paulis if xpart(s)==x] for x in xc]
        for qs in it.product(*opts):
            Qs=[Q for _,Q in qs]; sk=[typ(Q) for Q in Qs]
            if 0 in sk: continue
            ok=True; sij={}
            for i in range(k):
                for j in range(i+1,k):
                    a=Qs[j]@Qs[i].T; b=Qs[i]@Qs[j].T
                    if np.array_equal(a,b): sij[i,j]=1
                    elif np.array_equal(a,-b): sij[i,j]=-1
                    else: ok=False
            # distinct pair products must not collide (else separate vanishing is still sufficient; fine)
            for A in As:
                cands=[]
                for i,w in enumerate(part):
                    cands.append([B for B in W[w] if typ(B@H.T)==sk[i] and np.array_equal(B@A.T,-sk[i]*(A@B.T))])
                if any(not c for c in cands): continue
                sol=[None]*k
                def rec(i):
                    if i==k: return True
                    for B in cands[i]:
                        if all(np.array_equal(B@sol[j].T, -sij[j,i]*(sol[j]@B.T)) for j in range(i)):
                            sol[i]=B
                            if rec(i+1): return True
                    return False
                if rec(0):
                    M=np.kron(A,np.eye(8,dtype=int))+2*sum(np.kron(B,Q) for B,Q in zip(sol,Qs))
                    N=np.kron(H,np.eye(8,dtype=int))
                    good=np.array_equal(M@M.T,48*np.eye(32,dtype=int)) and np.array_equal(M@N.T,N@M.T)
                    cnt=[(np.abs(M[0])==v).sum() for v in (0,1,2)]
                    print('candidate',part,[s for s,_ in qs],good,cnt,flush=True)
                    if good and cnt==[17,4,11]:
                        json.dump(dict(t=32,x=4,y=11,M=M.tolist(),N=N.tolist(),A=A.tolist(),B=[b.tolist() for b in sol],Q=[s for s,_ in qs]),open('pair_t32_kron.json','w'))
                        print('FOUND'); sys.exit(0)
                    break
    print('part',part,'done',flush=True)
