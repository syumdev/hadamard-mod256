#!/usr/bin/env python3
"""Independent bounded signature search. No certificate files are read.
Requires numpy and sympy. Outputs candidate parameters, NOT full matrix proof.
"""
import argparse, itertools as it, json
import numpy as np
import sympy as sp
M=256

def table(q,k):
    # Joint class frequencies for x and x+u, with chi(u)=(-1)^(k-1).
    w=[1,(q-1)//2,(q-1)//2]
    if k==0: return np.diag(w)
    out=np.zeros((3,3),dtype=np.int64)
    c=1 if k==1 else -1; nc=c*((-1)**((q-1)//2))
    out[0,k]=1; out[1 if nc==1 else 2,0]=1
    for i,x in enumerate([1,-1],1):
        for j,y in enumerate([1,-1],1):
            v=q-2-x*nc-y*c-x*y
            if v%4: raise ValueError('noninteger class count')
            out[i,j]=v//4
    if not (np.all(out.sum(0)==w) and np.all(out.sum(1)==w) and np.all(out>=0)): raise ValueError('bad table')
    return out

def catalog(a,b):
    T=np.array([np.kron(table(a,i),table(b,j)) for i,j in it.product(range(3),repeat=2)])
    weights=np.diag(T[0]); out={}; sym={}
    neg=[3*(3-i if i and a%4==3 else i)+(3-j if j and b%4==3 else j) for i,j in it.product(range(3),repeat=2)]
    for m in range(512):
        v=1-2*((m>>np.arange(9))&1); r=int(v@weights)%M
        if r not in (1,129): continue
        c=tuple(int(x) for x in (v@T@v)[1:]%M)
        out.setdefault((r,c),m)
        if all((m>>i&1)==(m>>neg[i]&1) for i in range(9)): sym.setdefault((r,c),m)
    return out,sym

def pair_find(D,t,target):
    for r in (1,129):
        V={s:m for (rr,s),m in D.items() if rr==r}
        if t==2:
            for s,m in V.items():
                k=tuple((target-x)%M for x in s)
                if k in V: return [m,V[k]],[r]*2
        if t==4:
            P={}
            for (s,m),(z,k) in it.combinations_with_replacement(V.items(),2):
                key=tuple((x+y)%M for x,y in zip(s,z)); P.setdefault(key,(m,k))
                comp=tuple((target-x)%M for x in key)
                if comp in P: return [m,k,*P[comp]],[r]*4

def dyadic_find(D,S,h,target):
    WD={}
    for (r,s),m in D.items(): WD.setdefault(tuple(h*x%M for x in s),(m,r))
    for (r,v),m in S.items():
        for (rr,z),k in S.items():
            if r!=rr: continue
            c=tuple((target-(h-1)*x-y)%M for x,y in zip(v,z))
            if c in WD:
                w,rw=WD[c]; return [w,m,k],[rw,r,rr]

def seed(s):
    if s>=4 and (s-1)%4==3 and sp.isprime(s-1): return ['I',s-1]
    if s>=4 and s%2==0 and (s//2-1)%4==1 and sp.isprime(s//2-1): return ['II',s//2-1]

def patch(N):
    for t in (2,4,8):
        for p in range(129,(N-4)//t+2,128):
            s=N-t*(p-1); typ=seed(s)
            if not typ: continue
            for a in sp.divisors(p):
                b=p//a
                if a<3 or a>b or not all(len(sp.factorint(q))==1 for q in (a,b)): continue
                D,S=catalog(a,b)
                hit=pair_find(D,t,(t-s)%M) if t<=4 else dyadic_find(D,S,t//2,(t-s)%M)
                if hit:
                    masks,rs=hit
                    return dict(N=N,s=s,seed=typ,p=p,a=a,b=b,t=t,masks=masks,row_sums=rs,kind='rank2/4' if t<=4 else 'dyadic',status='local candidate; seed corner and full matrix still require independent verification')
    return None

def cyclotomic(q,e):
    if not sp.isprime(q) or (q-1)%e: raise ValueError('require prime q and index e dividing q-1')
    g=int(sp.primitive_root(q)); c=np.zeros(q,dtype=int); x=1
    for j in range(q-1): c[x]=1+j%e; x=x*g%q
    reps=[int(np.flatnonzero(c==i)[0]) for i in range(1,e+1)]
    T=np.array([np.bincount((e+1)*c+np.roll(c,-u),minlength=(e+1)**2).reshape(e+1,e+1) for u in reps],dtype=np.int64)
    masks=np.arange(1<<e,dtype=np.int64)*2; V=1-2*((masks[:,None]>>np.arange(e+1))&1)
    corr=np.einsum('mi,kij,mj->mk',V,T,V,optimize=True)
    D={}
    for m,row in zip(masks,corr): D.setdefault(tuple(int(x) for x in row%M),int(m))
    P={}
    for (s,m),(z,k) in it.combinations_with_replacement(D.items(),2):
        key=tuple((x+y)%M for x,y in zip(s,z)); P.setdefault(key,(m,k)); comp=tuple(-x%M for x in key)
        if comp in P:
            found=[m,k,*P[comp]]; W=np.array([1-2*((v>>c)&1) for v in found]); C=[int(np.sum(W*np.roll(W,j,axis=1))) for j in range(q)]
            if C[0]!=4*q or any(x%M for x in C[1:]): raise ValueError('full shift replay failed')
            return dict(q=q,e=e,root=g,order=4*q,masks=found,nonzero_correlations=sorted(set(C[1:])),status='all scalar shifts checked; GS assembly still to verify')
    return None

if __name__=='__main__':
    ap=argparse.ArgumentParser(); ap.add_argument('--patch',type=int,nargs='*',default=[]); ap.add_argument('--cyclotomic',type=int,nargs=2,action='append',default=[]); args=ap.parse_args()
    for N in args.patch: print(json.dumps({'target':N,'result':patch(N)}),flush=True)
    for q,e in args.cyclotomic: print(json.dumps({'target':4*q,'result':cyclotomic(q,e)}),flush=True)
