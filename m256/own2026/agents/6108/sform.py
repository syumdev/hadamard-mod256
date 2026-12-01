"""M = N S with S symmetric, S^2 = 12 I, N N^T = 4 I  =>  M M^T = 48 I and M N^T = N S N^T symmetric.
Search N (rows = weight-4 vectors n with the required pattern of nS) as a 16-clique of orthogonal rows."""
import numpy as np, itertools as it, sys, json
A3=np.array([[1,1,1,0],[1,-1,0,1],[1,0,-1,-1],[0,1,-1,1]])
H=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]])
I4=np.eye(4,dtype=int)
def cands(S):
    t=len(S); out=[]
    for sub in it.combinations(range(t),4):
        for sg in it.product([1,-1],repeat=3):
            n=np.zeros(t,dtype=int); n[list(sub)]=(1,)+sg
            m=n@S; a=np.abs(m)
            if (a==1).sum()==4 and (a==2).sum()==11 and (a==0).sum()==1 and set(np.flatnonzero(a==1))==set(sub):
                out.append(n)
    return np.array(out)
def clique(C,k=16):
    G=(C@C.T==0)
    n=len(C); best=[]
    sys.setrecursionlimit(10000)
    def rec(R,P):
        nonlocal best
        if len(R)>len(best): best=list(R)
        if len(R)==k: return True
        if len(R)+len(P)<k: return False
        for v in list(P):
            if rec(R+[v],[u for u in P if u>v and G[v,u]]): return True
        return False
    rec([],list(range(n)))
    return best
if __name__=='__main__':
    Ss={'A3xH':np.kron(A3,H),'HxA3':np.kron(H,A3)}
    for name,S in Ss.items():
        assert np.array_equal(S,S.T) and np.array_equal(S@S,12*np.eye(16,dtype=int))
        C=cands(S); print(name,'cands',len(C),flush=True)
        if len(C)==0: continue
        b=clique(C); print(' best clique',len(b),flush=True)
        if len(b)==16:
            N=C[b]; M=N@S
            print('FOUND',np.array_equal(M@M.T,48*np.eye(16,dtype=int)),np.array_equal(M@N.T,N@M.T))
            json.dump(dict(t=16,x=4,y=11,M=M.tolist(),N=N.tolist(),S=S.tolist()),open('pair_t16_sform.json','w'))
            break
