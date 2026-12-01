#!/usr/bin/env python3
"""Replay of the finite reduction and the three non-catalog witnesses.
Ordinary Hadamard existence for all non-exceptional base/seed orders is a
literature input (Egan et al., arXiv:2610.27175v2, Table 5), not verified here.
No external matrix data are needed to verify the three exceptional witnesses
or the 16 coupling matrices.
"""
import numpy as np
from pathlib import Path
from collections import Counter
from verify_2876_mod128 import build,verify,cats
from mod256_reduction import ledger,pair_coupling
from skew_core_reduction import UNKNOWN,paley_skew
from mod128_character_audit import words

M=128

def skew27():
    # GF(27) = GF(3)[x]/(x^3-x-1); polynomial has no root in GF(3).
    assert all((x**3-x-1)%3!=0 for x in range(3))
    p=3; q=27
    digits=[[a//3**j%3 for j in range(3)] for a in range(q)]
    enc=lambda v:sum(c*3**j for j,c in enumerate(v))
    def mul(a,b):
        z=[0]*5
        for i,x in enumerate(digits[a]):
            for j,y in enumerate(digits[b]):z[i+j]=(z[i+j]+x*y)%3
        for k in (4,3):
            z[k-3]=(z[k-3]+z[k])%3
            z[k-2]=(z[k-2]+z[k])%3
        return enc(z[:3])
    chi=np.full(q,-1,dtype=np.int64);chi[0]=0
    for a in range(1,q):chi[mul(a,a)]=1
    C=np.array([[chi[enc([(y-x)%3 for x,y in zip(a,b)])] for b in digits] for a in digits],dtype=np.int64)
    S=np.zeros((q+1,q+1),dtype=np.int64);S[0,1:]=1;S[1:,0]=-1;S[1:,1:]=C
    assert np.array_equal(S.T,-S) and np.array_equal(S@S.T,q*np.eye(q+1,dtype=np.int64))
    return S

def gs_direct(W):
    L=W.shape[1]; i=np.arange(L)[:,None];j=np.arange(L)[None,:]
    A=[w[(j-i)%L] for w in W]; rev=(-np.arange(L))%L
    a,b,c,d=A;br,cr,dr=[x[:,rev] for x in (b,c,d)];bt,ct,dt=[x.T[:,rev] for x in (b,c,d)]
    return np.block([[a,-br,-cr,-dr],[br,a,-dt,ct],[cr,dt,a,-bt],[dr,-ct,bt,a]]).astype(np.int8)

def verify_any(H):
    n=len(H);assert H.shape==(n,n) and np.all(abs(H)==1)
    packed=[int.from_bytes(r.tobytes(),'little') for r in np.packbits(H<0,axis=1)]
    count=0;zero=0
    for i,x in enumerate(packed):
        for y in packed[:i]:
            z=n-2*(x^y).bit_count();assert z%M==0,(n,i,z)
            count+=1;zero+=(z==0)
    assert count==n*(n-1)//2
    print('PASS',n,'pairs',count,'zero',zero,flush=True)

if __name__=='__main__':
    base,rows=ledger(M)
    assert len(base)==201 and max(base)==3292
    assert base&UNKNOWN=={2396,2876,3004}
    assert set(a for a,*_ in rows)==set(range(4,M,8))
    for a,b,d,T,h in rows:
        assert 0<h<=b and T-a==h*M and T==b*(a-d)
        P=pair_coupling(b) if d==2 else (skew27() if b==28 else paley_skew(b-1))
        assert P.shape==(b*d,b*d)
        assert np.array_equal(P.T,-P) and np.array_equal(P@P.T,(b-1)*np.eye(b*d,dtype=np.int64))
        for i in range(b):
            for j in range(b):
                block=P[i*d:(i+1)*d,j*d:(j+1)*d]
                assert np.all(np.sum(abs(block),axis=0)==int(i!=j))
                assert np.all(np.sum(abs(block),axis=1)==int(i!=j))
        assert a not in UNKNOWN and a+M not in UNKNOWN
        # Explicit interval of h consecutive residue-class seeds and induction step.
        assert all((T+j*M)==(b-j)*(a-d)+j*(a+M-d) for j in range(h))
        print('residue',a,'cores',b,'deleted',d,'threshold',T,'base cases',h)
    print('BASE CASES 201: 198 published ordinary Hadamard existence inputs + 3 explicit witnesses')
    print('Small exact induction seeds: orders 4 through 252 congruent to 4 modulo 8 (published inputs)')
    for n in (2396,3004):
        W=words(n);assert W.shape==(4,n//4)
        C=[int(np.sum(W*np.roll(W,t,axis=1))) for t in range(1,n//4)]
        assert all(c%M==0 for c in C)
        print('Local correlations',n,sorted(set(C)),flush=True)
        verify_any(gs_direct(W))
    verify(build())
    print('COMPLETE: numerical witnesses and finite ledger pass. General proof in UNIVERSAL128_PROOF.md; ordinary existence inputs are cited, not reconstructed.')
