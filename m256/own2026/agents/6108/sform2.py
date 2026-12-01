"""S = sum c_k P_k (P_k symmetric signed-permutation Pauli strings on 4 qubits, pairwise anticommuting,
sum c_k^2 = 12), optionally conjugated by U in {I, (H4/2) (x) I4, I4 (x) (H4/2), H16/4}; S symmetric, S^2 = 12 I.
Then N = 16-clique of weight-4 rows n with nS having pattern (|.|=1 exactly on supp n, eleven 2s, one 0)."""
import numpy as np, itertools as it, json, sys
from sform import clique
X=np.array([[0,1],[1,0]]); Z=np.array([[1,0],[0,-1]]); Y=X@Z; I2=np.eye(2,dtype=int)
P1=[I2,X,Z,Y]
paulis=[]
for w in it.product(range(4),repeat=4):
    P=np.array([[1]])
    for k in w: P=np.kron(P,P1[k])
    if np.array_equal(P,P.T) and w!=(0,0,0,0): paulis.append((w,P))
print('symmetric paulis',len(paulis))
def anti(P,Q): return not np.any(P@Q+Q@P)
H4=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]]); I4=np.eye(4,dtype=int)
Us={'I':np.eye(16),'HxI':np.kron(H4/2,I4),'IxH':np.kron(I4,H4/2),'HxH':np.kron(H4,H4)/4}
subs=list(it.combinations(range(16),4))
SG=np.array(list(it.product([1,-1],repeat=3)))
def cands(S):
    out=[]
    for sub in subs:
        R=S[list(sub)]  # 4x16
        V=np.c_[np.ones(8),SG]@R  # 8 x16
        for k in range(8):
            m=V[k]; a=np.abs(m)
            if np.allclose(m,np.round(m)):
                a=np.round(a)
                if (a==1).sum()==4 and (a==2).sum()==11 and (a==0).sum()==1 and set(np.flatnonzero(a==1))==set(sub):
                    n=np.zeros(16,dtype=int); n[list(sub)]=np.r_[1,SG[k]]; out.append(n)
    return np.array(out)
seenS=set(); tried=0
coefsets=[(3,1,1,1),(2,2,1,1,1,1),(1,)*12,(2,1,1,1,1,1,1,1,1)]
idx=range(len(paulis))
# anticommuting cliques of paulis up to size 6
G=np.array([[anti(paulis[i][1],paulis[j][1]) for j in idx] for i in idx])
def anticliques(k):
    res=[]
    def rec(R,P):
        if len(R)==k: res.append(R); return
        for v in P: rec(R+[v],[u for u in P if u>v and G[v,u]])
    rec([],list(idx)); return res
for cs in [(3,1,1,1),(2,2,1,1,1,1)]:
    AC=anticliques(len(cs)); print(cs,'anticommuting sets',len(AC),flush=True)
    rng=np.random.default_rng(1)
    order=rng.permutation(len(AC))[:400]
    for ii in order:
        R=AC[ii]
        for perm in set(it.permutations(cs)):
            S0=sum(c*paulis[r][1] for c,r in zip(perm,R))
            for un,U in Us.items():
                S=U@S0@U.T
                key=np.round(S*4).astype(int).tobytes()
                if key in seenS: continue
                seenS.add(key); tried+=1
                C=cands(S)
                if len(C)<16: continue
                b=clique(C)
                print(cs,R,perm,un,'cands',len(C),'clique',len(b),flush=True)
                if len(b)==16:
                    N=C[b]; M=np.round(N@S).astype(int)
                    ok=np.array_equal(M@M.T,48*np.eye(16,dtype=int)) and np.array_equal(M@N.T,N@M.T)
                    print('FOUND',ok,flush=True)
                    if ok:
                        json.dump(dict(t=16,x=4,y=11,M=M.tolist(),N=N.tolist()),open('pair_t16_sform.json','w')); sys.exit(0)
print('tried',tried)
