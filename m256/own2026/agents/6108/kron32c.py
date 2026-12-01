"""Faster version of kron32b (same ansatz).  Work with X_k = B_k H^T, Y = A H^T:
 Y sym, Y^2=16I; X_k type s_k (sym/antisym), X_k Y = -Y X_k;  X_i X_j^T = -s_ij X_j X_i^T;  B_k = X_k H/4 in W(4,w_k).
Signatures (s_k, s_ij) collected from 3-qubit signed Pauli strings with distinct X-parts."""
import numpy as np, itertools as it, json, sys
H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]); I4=np.eye(4,dtype=int)
rows={w:[np.array(v) for v in it.product([1,-1,0],repeat=4) if sum(1 for a in v if a)==w] for w in (1,2,3,4)}
W={}
for w,R in rows.items():
    out=[]
    def rec(cur):
        if len(cur)==4: out.append(np.array(cur)); return
        for r in R:
            if all(r@c==0 for c in cur): rec(cur+[r])
    rec([]); W[w]=out
print({w:len(v) for w,v in W.items()},flush=True)
def typ(X): return 1 if np.array_equal(X,X.T) else (-1 if np.array_equal(X,-X.T) else 0)
Xs={(w,s):[B@H.T for B in W[w] if typ(B@H.T)==s] for w in W for s in (1,-1)}
print({k:len(v) for k,v in Xs.items()},flush=True)
Ys=[A@H.T for A in W[4] if typ(A@H.T)==1]
X2=np.array([[0,1],[1,0]]); Z2=np.diag([1,-1]); I2=np.eye(2,dtype=int); Y2=X2@Z2
P={'I':I2,'X':X2,'Z':Z2,'Y':Y2}
paulis=[(''.join(s),np.kron(np.kron(P[s[0]],P[s[1]]),P[s[2]])) for s in it.product('IXZY',repeat=3) if any(c in 'XY' for c in s)]
xpart=lambda s: tuple(c in 'XY' for c in s)
parts=sorted({tuple(sorted(p,reverse=True)) for k in range(3,8) for p in it.product((1,2,3,4),repeat=k) if sum(p)==11})
print('parts',parts,flush=True)
def sigs(k):
    # symplectic shortcut: string over I,X,Z,Y; x-bit (X,Y), z-bit (Z,Y); type = (-1)^{#Y}; commutation c = (-1)^{x_i.z_j + z_i.x_j}
    info=[(s,tuple(c in 'XY' for c in s),tuple(c in 'ZY' for c in s),(-1)**s.count('Y')) for s,_ in paulis]
    S={}
    xs=sorted(set(i[1] for i in info))
    for xc in it.combinations(xs,k):
        opts=[[i for i in info if i[1]==x] for x in xc]
        for qs in it.product(*opts):
            sk=tuple(q[3] for q in qs); sij=[]
            for i in range(k):
                for j in range(i+1,k):
                    c=(-1)**(sum(a and b for a,b in zip(qs[i][1],qs[j][2]))+sum(a and b for a,b in zip(qs[i][2],qs[j][1])))
                    sij.append(((i,j),sk[i]*sk[j]*c))
            S.setdefault((sk,tuple(sij)),[q[0] for q in qs])
    return S
SIG={k:sigs(k) for k in range(3,8)}
print({k:len(v) for k,v in SIG.items()},flush=True)
for Y in Ys:
    U={key:[X for X in L if np.array_equal(X@Y,-(Y@X))] for key,L in Xs.items()}
    for part in parts:
        k=len(part)
        for (sk,sijl),names in SIG[k].items():
            for perm in set(it.permutations(range(k))):
                pass
            sij=dict(sijl)
            # assign weights to positions: try all distinct orderings of part over the k Paulis
            for wp in set(it.permutations(part)):
                cands=[U[(wp[i],sk[i])] for i in range(k)]
                if any(not c for c in cands): continue
                sol=[None]*k
                def rec(i):
                    if i==k: return True
                    for X in cands[i]:
                        if all(np.array_equal(sol[j]@X.T, -sij[j,i]*(X@sol[j].T)) for j in range(i)):
                            sol[i]=X
                            if rec(i+1): return True
                    return False
                if rec(0):
                    Qs=[dict(paulis)[nm] for nm in names]
                    A=(Y@H)//4; Bs=[(X@H)//4 for X in sol]
                    M=np.kron(A,np.eye(8,dtype=int))+2*sum(np.kron(B,Q) for B,Q in zip(Bs,Qs)); N=np.kron(H,np.eye(8,dtype=int))
                    good=np.array_equal(M@M.T,48*np.eye(32,dtype=int)) and np.array_equal(M@N.T,N@M.T)
                    cnt=[int((np.abs(M[0])==v).sum()) for v in (0,1,2)]
                    print('candidate',wp,names,good,cnt,flush=True)
                    if good:
                        json.dump(dict(t=32,x=4,y=11,M=M.tolist(),N=N.tolist()),open('pair_t32_kron.json','w')); print('FOUND'); sys.exit(0)
print('none')
