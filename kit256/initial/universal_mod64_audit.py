"""Audit of the finite reduction and the three exceptional witnesses.
Literature inputs: Egan et al. arXiv:2610.27175v2, Table 5 (all other orders <=10000 known),
and skew Hadamard existence for multiples of four <=60 (Table 3 and cited references).
This program checks the finite arithmetic and reconstructs exceptional matrices independently.
"""
import numpy as np
from mod64_2876_own_certificate import build,verify
from skew_core_reduction import UNKNOWN,threshold

def gs(words):
    n=len(words[0]);A,B,C,D=[np.array([np.roll(w,i) for i in range(n)]) for w in words];R=np.eye(n,dtype=np.int64)[(-np.arange(n))%n]
    return np.block([[A,-B@R,-C@R,-D@R],[B@R,A,-D.T@R,C.T@R],[C@R,D.T@R,A,-B.T@R],[D@R,-C.T@R,B.T@R,A]])
def cats(p):
    c=np.full(p,2,dtype=np.int64);c[0]=0
    for i in range(1,p):c[i*i%p]=1
    return c

def get2676():
    L=669;x=np.arange(L);c=3*cats(3)[x%3]+cats(223)[x%223];m=np.array([384,462,488,502],dtype=np.int64)
    w=1-2*((m[:,None]>>c)&1)
    for t in range(1,L):
        v=int(np.sum(w*np.roll(w,t,axis=1)));assert v==(2432 if t%3==0 else 0)
    return gs(w)
def get3004():
    p=751;c=cats(p);P=np.where(c==2,-1,1);K=np.ones(p,dtype=np.int64);K[0]=-1
    w=np.array([P,K,K,K]);assert all(np.sum(w*np.roll(w,t,axis=1))==2240 for t in range(1,p))
    return gs(w)

if __name__=='__main__':
    base=set();print('residue, outer size, threshold, finite base count')
    for a in range(4,64,4):
        b,T=threshold(64,a);assert (T-a)//64<=b;B=set(range(a,T,64));base|=B
        print(a,b,T,len(B))
    print('total base orders:',len(base),'literature exceptions:',sorted(base&UNKNOWN));assert len(base)==203 and base&UNKNOWN=={2676,2876,3004}
    for N,make in [(2676,get2676),(2876,build),(3004,get3004)]:
        H=make();assert H.shape==(N,N) and np.all(abs(H)==1);verify(H)
    print('All three exceptional constructions independently verified. Universal mod64 follows with cited exact/skew Hadamard existence inputs.')
