#!/usr/bin/env python3
"""Independent exact replay of the 54 new MH_256 certificates.
Run: python verify.py [--full ORDER] [--write-packed ORDER]
Requires numpy and sympy. No search, network, or original matrices.
"""
import argparse, collections, json, pathlib
import numpy as np
import sympy as sp
ROOT=pathlib.Path(__file__).resolve().parent

def require(x,msg):
    if not bool(x): raise ValueError(msg)

def cat(p,d):
    g=int(sp.primitive_root(p)); c=np.zeros(p,dtype=np.int64); a=1
    for i in range(p-1): c[a]=1+i%d; a=a*g%p
    return c

def orbits(q,d):
    c=np.full(q,-1,dtype=np.int64)
    if d=='units':
        fac=sp.factorint(q); p=next(iter(fac)); e=fac[p]
        return np.array([min(e,next((i for i in range(e+1) if x%p**(i+1)!=0),e)) for x in range(q)])
    h=pow(int(sp.primitive_root(q)),int(d),q); i=0
    for x in range(q):
        if c[x]>=0: continue
        y=x
        while c[y]<0: c[y]=i; y=y*h%q
        i+=1
    return c

def words(m,desc,masks):
    x=np.arange(m); c=np.zeros(m,dtype=np.int64)
    if ':' in desc:
        for part in desc.split(','):
            q,d=part.split(':'); q=int(q); a=orbits(q,d)
            c=c*(int(a.max())+1)+a[x%q]
    else:
        a=list(map(int,desc.split(',')))
        for p,d in zip(a[::2],a[1::2]): c=c*(d+1)+cat(p,d)[x%p]
    require(len(masks)==4,'four masks required')
    require(all(0<=int(k)<1<<(int(c.max())+1) for k in masks),'mask outside category range')
    return 1-2*((np.array(masks,dtype=np.int64)[:,None]>>c)&1)

def check(n,groups,M=256):
    require(n>0 and n%4==0,'invalid order')
    require(sum(g['m']*g['count'] for g in groups)==n//4,'group sizes')
    R=[]; W=[]
    for g in groups:
        m=g['m']; w=words(m,g['desc'],g['masks']); r=w.sum(axis=1)
        require(w.shape==(4,m) and np.all(abs(w)==1),'binary words')
        C=[int(np.sum(w*np.roll(w,t,axis=1))) for t in range(1,m)]
        require(all((z-4*m+n)%M==0 for z in C),f'{n}/{m}: local correlation')
        if 'row_sums' in g: require(r.tolist()==g['row_sums'],'row sums')
        if 'correlation_histogram' in g: require(dict(collections.Counter(C))=={int(k):v for k,v in g['correlation_histogram'].items()},'correlation histogram')
        R.extend([(m,r)]*g['count']); W.extend([w]*g['count'])
    for i,(m,r) in enumerate(R):
        for p,s in R[:i]:
            v=(r-s)%M
            require(np.all(v==v[0]),f'{n}: cross commutativity')
            require((int(r.sum()+s.sum())+n-4*(m+p))%M==0,f'{n}: cross Gram')
    return W

def build(n,W):
    L=n//4; a=[np.ones((L,L),dtype=np.int8) for _ in range(4)]; rev=np.empty(L,dtype=np.int64); lo=0
    for w in W:
        m=w.shape[1]; j=np.arange(m); ix=(j[None,:]-j[:,None])%m;rev[lo:lo+m]=lo+(-j)%m
        for k in range(4):a[k][lo:lo+m,lo:lo+m]=w[k,ix]
        lo+=m
    A,B,C,D=a
    H=np.block([[A,-B[:,rev],-C[:,rev],-D[:,rev]],[B[:,rev],A,-D.T[:,rev],C.T[:,rev]],[C[:,rev],D.T[:,rev],A,-B.T[:,rev]],[D[:,rev],-C.T[:,rev],B.T[:,rev],A]])
    require(H.shape==(n,n) and np.all(abs(H)==1),'full matrix shape/binary')
    return H

def full(H,M):
    n=H.shape[0]
    for label,X in [('rows',H),('columns',H.T)]:
        W=[int.from_bytes(row.tobytes(),'little') for row in np.packbits(X<0,axis=1)]
        total=0
        for i,x in enumerate(W):
            for j in range(i):
                d=n-2*(x^W[j]).bit_count()
                if d%M:raise ValueError(f'{label} {i},{j}: dot={d}')
                total+=1
        require(total==n*(n-1)//2,'pair count')
        print(f'FULL PASS {n}, mod {M}, {label}: {total} distinct pairs',flush=True)

def main():
    p=argparse.ArgumentParser();p.add_argument('--full',type=int);p.add_argument('--write-packed',type=int);p.add_argument('--prior128',action='store_true');a=p.parse_args()
    cert={int(k):v for k,v in json.loads((ROOT/'certificates.json').read_text()).items()}
    for n,g in sorted(cert.items()):check(n,g);print(f'LOCAL PASS {n}')
    print(f'{len(cert)} certificates passed every nonzero local shift and cross-group equation.')
    if a.full is not None:full(build(a.full,check(a.full,cert[a.full])),256)
    if a.write_packed is not None:
        n=a.write_packed;H=build(n,check(n,cert[n]));np.packbits(H<0,axis=1,bitorder='little').tofile(ROOT/f'{n}.packed')
        np.packbits(H.T<0,axis=1,bitorder='little').tofile(ROOT/f'{n}.columns.packed')
    if a.prior128:
        g=[dict(m=411,count=1,desc='3,2,137,2',masks=[510,163,17,73]),dict(m=77,count=4,desc='7,2,11,2',masks=[486,416,121,292])]
        full(build(2876,check(2876,g,128)),128)
if __name__=='__main__':main()
