#!/usr/bin/env python3
"""Standalone explicit modular Hadamard certificate, order 2876 modulo 128.
Requires Python 3.10+ and numpy. No database, search, network or other files.
Run python verify_2876_mod128.py [--save].
All Gram checks are exact integer arithmetic; the final verifier uses bitcounts.
"""
from collections import Counter
from pathlib import Path
import sys, numpy as np

M=128
SIZES=[411,77,77,77,77]
MASKS={(3,137):[510,163,17,73], (7,11):[486,416,121,292]}

def cats(p):
    c=np.full(p,2,dtype=np.int64);c[0]=0
    for x in range(1,p): c[x*x%p]=1
    return c

def words(p,q):
    x=np.arange(p*q,dtype=np.int64)
    c=3*cats(p)[x%p]+cats(q)[x%q]
    return 1-2*((np.array(MASKS[p,q],dtype=np.int64)[:,None]>>c)&1)

def build():
    L=sum(SIZES); N=4*L
    assert N==2876
    W=[words(3,137)]+[words(7,11)]*4
    r=[v.sum(axis=1) for v in W]
    # Check every local shift and every cross-group scalar equation.
    for a,(p,v) in enumerate(zip(SIZES,W)):
        assert v.shape==(4,p) and np.all(abs(v)==1)
        C=[int(np.sum(v*np.roll(v,t,axis=1))) for t in range(p)]
        assert C[0]==4*p
        assert all((z-(4*p-N))%M==0 for z in C[1:])
        print('Group',a,'length',p,'row sums',r[a].tolist(),'nonzero shift correlations',dict(sorted(Counter(C[1:]).items())))
    for a,p in enumerate(SIZES):
        for b,q in enumerate(SIZES):
            if a==b:continue
            dif=r[a]-r[b]
            assert all((int(x)-int(dif[0]))%M==0 for x in dif)
            assert (int(r[a].sum()+r[b].sum())+4*(L-p-q))%M==0
    # Four 719x719 matrices, with circulants on the diagonal and +1 elsewhere.
    A=[np.ones((L,L),dtype=np.int64) for _ in range(4)]
    reverse=np.empty(L,dtype=np.int64);lo=0
    for p,v in zip(SIZES,W):
        j=np.arange(p);rev=(-j)%p;reverse[lo:lo+p]=lo+rev
        for k in range(4): A[k][lo:lo+p,lo:lo+p]=v[k,(j[None,:]-j[:,None])%p]
        lo+=p
    a,b,c,d=A
    # X R and X^T R are just column permutations, not floating point operations.
    br,cr,dr=[X[:,reverse] for X in (b,c,d)]
    btr,ctr,dtr=[X.T[:,reverse] for X in (b,c,d)]
    H=np.block([[a,-br,-cr,-dr],[br,a,-dtr,ctr],[cr,dtr,a,-btr],[dr,-ctr,btr,a]])
    assert H.shape==(N,N) and np.all(abs(H)==1)
    return H.astype(np.int8)

def verify(H):
    N=H.shape[0];assert H.shape==(2876,2876) and np.all(abs(H)==1)
    # Packed bits, XOR and population count: dot(x,y)=N-2*HammingDistance(x,y).
    W=[int.from_bytes(row.tobytes(),'little') for row in np.packbits(H<0,axis=1)]
    C=Counter()
    for i,x in enumerate(W):
        for y in W[:i]: C[N-2*(x^y).bit_count()]+=1
    assert sum(C.values())==N*(N-1)//2
    assert all(k%M==0 for k in C)
    print('Verified shape:',H.shape,'distinct row pairs:',sum(C.values()))
    print('Exact off-diagonal inner products:',dict(sorted(C.items())))
    print('Modulo 128: PASS; modulo 256 failing pairs:',sum(v for k,v in C.items() if k%256))
    return C

if __name__=='__main__':
    H=build();verify(H)
    if '--save' in sys.argv:
        path=Path(__file__).with_name('mod128_2876_explicit.npz')
        np.savez_compressed(path,H=H);print('Saved',path)
