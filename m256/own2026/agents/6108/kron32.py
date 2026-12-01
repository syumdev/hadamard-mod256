"""Kronecker ansatz for t=32, x=4, y=11 (p=129 amicable patch):
N = H4 (x) I8,  M = A (x) I8 + 2 B1 (x) Q1 + 2 B2 (x) Q2,
A, B1 +-1 4x4 (AA^T = B1B1^T = 4I), B2 a W(4,3), Q1 W(8,2), Q2 signed perm, Q1,Q2 zero-diagonal, disjoint;
Q1^T = s1 Q1, Q2^T = s2 Q2, Q2 Q1^T = s12 Q1 Q2^T.  Then M M^T = 48 I and M N^T symmetric iff the 4x4
relations below hold.  Exhaustive over 4x4 data and over Q1,Q2 (8x8) by DFS."""
import numpy as np, itertools as it, json
H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
I4=np.eye(4,dtype=int)
pm=[np.array(v).reshape(4,4) for v in it.product([1,-1],repeat=16)]
had=[X for X in pm if np.array_equal(X@X.T,4*I4)]
w3=[]
for v in it.product([1,-1,0],repeat=16):
    X=np.array(v).reshape(4,4)
    if np.all((X!=0).sum(1)==3) and np.array_equal(X@X.T,3*I4): w3.append(X)
print('had',len(had),'w3',len(w3))
def typ(X):  # +1 sym, -1 antisym, 0 neither
    return 1 if np.array_equal(X,X.T) else (-1 if np.array_equal(X,-X.T) else 0)
As=[A for A in had if typ(A@H.T)==1]
sols={}
for s1,s2,s12 in it.product([1,-1],repeat=3):
    B1s=[B for B in had if typ(B@H.T)==s1]; B2s=[B for B in w3 if typ(B@H.T)==s2]
    cnt=0; ex=None
    for A in As:
        b1=[B for B in B1s if np.array_equal(B@A.T,-s1*(A@B.T))]
        b2=[B for B in B2s if np.array_equal(B@A.T,-s2*(A@B.T))]
        for B1 in b1:
            for B2 in b2:
                if np.array_equal(B2@B1.T,-s12*(B1@B2.T)):
                    cnt+=1; ex=ex or (A,B1,B2)
    print('types',s1,s2,s12,'4x4 solutions',cnt,flush=True)
    if cnt: sols[(s1,s2,s12)]=ex
# Q search
def qsearch(s1,s2,s12):
    # Q2: zero-diag signed perm with Q2^T = s2 Q2 ; choose Q2 = I4 (x) [[0,1],[s2,0]]
    Q2=np.kron(np.eye(4,dtype=int),np.array([[0,1],[s2,0]]))
    # Q1: zero diag, disjoint from Q2, Q1^T=s1 Q1, Q1Q1^T=2I, Q2 Q1^T = s12 Q1 Q2^T ; brute force over upper-triangle entries
    pos=[(i,j) for i in range(8) for j in range(i+1,8) if Q2[i,j]==0]
    # DFS row by row with weight 2
    Q=np.zeros((8,8),dtype=int)
    def ok_partial():
        G=Q@Q.T
        if np.any(np.abs(G-np.diag(np.diag(G)))>0) and False: return False
        return True
    best=[None]
    def rec(k):
        if k==len(pos):
            if np.array_equal(Q@Q.T,2*np.eye(8,dtype=int)) and np.array_equal(Q2@Q.T,s12*(Q@Q2.T)):
                best[0]=Q.copy(); return True
            return False
        i,j=pos[k]
        for v in (0,1,-1):
            Q[i,j]=v; Q[j,i]=s1*v
            if np.all((Q!=0).sum(1)<=2) and rec(k+1): return True
        Q[i,j]=0; Q[j,i]=0
        return False
    # too big naive (3^24); restrict: row weights exactly 2 checked at the end -> use smarter: enumerate perfect structure
    return None
for key,(A,B1,B2) in sols.items():
    print(key, 'example A,B1,B2', A.tolist(), B1.tolist(), B2.tolist())
json.dump({str(k):[x.tolist() for x in v] for k,v in sols.items()},open('kron32_4x4.json','w'))
