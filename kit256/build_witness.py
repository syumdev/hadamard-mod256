#!/usr/bin/env python3
"""One modular base witness, in canonical little-endian packed row format.
Each invocation is a fresh process to avoid same-name imports between rounds.
No discovery searches. Existing constructors check binary entries before packing.
"""
import argparse,csv,json,os,sys,shutil
from pathlib import Path
import numpy as np
R=Path(__file__).resolve().parent

def need(x,msg):
    if not bool(x): raise RuntimeError(msg)
def read(p):return json.loads(p.read_text())
def enter(p):
    os.chdir(p);sys.path.insert(0,str(p))
def packed(H,n,out):
    need(H.shape==(n,n),'wrong witness size');need(np.all((H==1)|(H==-1)),'nonbinary witness')
    with out.open('wb') as f:
        for i in range(0,n,128):np.packbits(H[i:i+128]<0,axis=1,bitorder='little').tofile(f)

def gs_stream(W,n,out):
    # Same GS layout as Round 1; build row batches, not a dense n*n array.
    W=[np.asarray(w) for w in W];m=[w.shape[1] for w in W];L=sum(m)
    need(4*L==n and all(w.shape==(4,l) and np.all(abs(w)==1) for w,l in zip(W,m)),'invalid words')
    edges=np.r_[0,np.cumsum(m)];j=np.arange(L);rev=np.concatenate([edges[k]+(-np.arange(l))%l for k,l in enumerate(m)])
    # (word index, transpose, reverse columns, sign)
    tab=[[(0,0,0,1),(1,0,1,-1),(2,0,1,-1),(3,0,1,-1)],[(1,0,1,1),(0,0,0,1),(3,1,1,-1),(2,1,1,1)],[(2,0,1,1),(3,1,1,1),(0,0,0,1),(1,1,1,-1)],[(3,0,1,1),(2,1,1,-1),(1,1,1,1),(0,0,0,1)]]
    with out.open('wb') as f:
        for quad in range(4):
            for lo in range(0,L,128):
                rr=np.arange(lo,min(lo+128,L));block=np.empty((len(rr),n),np.int8)
                for q,(w,tr,rv,sg) in enumerate(tab[quad]):
                    A=np.full((len(rr),L),sg,np.int8);cc=rev if rv else j
                    for k,l in enumerate(m):
                        ri=np.flatnonzero((rr>=edges[k])&(rr<edges[k+1]));ci=np.flatnonzero((cc>=edges[k])&(cc<edges[k+1]))
                        if len(ri):
                            d=(cc[ci][None,:]-rr[ri][:,None])%l
                            A[np.ix_(ri,ci)]=sg*W[k][w,(-d)%l if tr else d]
                    block[:,q*L:(q+1)*L]=A
                np.packbits(block<0,axis=1,bitorder='little').tofile(f)

def build(n,out):
    ledger={int(r['order']):r for r in csv.DictReader((R/'base_certificate_index.csv').open())}
    row=ledger[n];need(row['classification']!='classical existence','classical inputs have separate proof/construction path');k=int(row['round']);path=R/row['certificate_or_reference'];d=path.parent
    if k==0:
        enter(R/'initial');from mod256_final_audit import exact_corr,cats,character_witness
        if path.suffix=='.json':
            p,q,ms=read(path)[str(n)];x=np.arange(p*q);cat=3*cats(p)[x%p]+cats(q)[x%q];W=1-2*((np.array(ms,dtype=np.int64)[:,None]>>cat)&1)
        else:
            a,b,_=character_witness(n,256);p=n//4;L=np.where(cats(p)==2,-1,1);K=np.ones(p,dtype=np.int64);K[0]=-1;W=np.array([L]*a+[K]*b+[np.ones(p,dtype=np.int64)]*(4-a-b))
        exact_corr(W,256);gs_stream([W],n,out);return
    enter(d)
    # Some constructors write packed rows internally. Remove stale candidates first.
    candidates=[d/f'{n}.packed',d/f'{n}.rows.packed']
    for f in candidates:f.unlink(missing_ok=True)
    if k==1:
        import verify as v;gs_stream(v.check(n,read(path)[str(n)]),n,out);return
    if k==2:
        import verify_border as v;rec=read(path)[str(n)];packed(v.build(v.check(n,rec['desc'],rec['masks'])),n,out);return
    if k==3:
        import verify as v;gs_stream([v.verify(n,read(path)[str(n)])],n,out);return
    if k in (4,5):
        import verify as v;gs_stream([v.replay(next(r for r in read(path) if r['order']==n))],n,out);return
    if k==6:
        import verify as v
        rec=read(path)[str(n)]
        if path.name=='patch_candidates.json':v.full(rec)
        elif path.name=='dyadic_verified.json':
            from dyadic_verify import patch,skew
            t,p,s=map(rec.get,('t','p','s'));H=v.seed_corner(v.paley(s,*rec['seed']),skew(t));K=patch(rec,True);packed(np.block([[K,np.repeat(H[:t,t:],p,axis=0)],[np.repeat(H[t:,:t],p,axis=1),H[t:,t:]]]),n,out);return
        else:
            from verify_chains import expand,local_corner
            H=v.paley(rec['s'],*rec['seed']);H=v.seed_corner(H,local_corner(rec['steps'][0]))
            for step in rec['steps']:H=expand(H,step)
            packed(H,n,out);return
    elif k==7:
        if path.name=='direct_certificates.json':
            import verify_direct as v;v.validate(next(r for r in read(path) if r['N']==n),True)
        else:
            import oct_verify as v;v.validate(read(path)[str(n)],True)
    elif k==9:
        import weighted_conference as v;v.verify(read(path)[str(n)],True)
    elif k==10:
        if path.name=='weighted_certificates.json':
            import verify_4348 as v;v.verify(read(path)[str(n)],True)
        else:
            import verify_direct_weighted as v;v.verify(read(path),True)
    elif k==11:
        import verify_236 as v;v.run(n,read(path)[str(n)],True)
    elif k==12:
        if n==5884:import solve5884 as v;v.build(read(path))
        elif n==7388:import solve7388 as v;v.build(read(path))
        elif n==7628:
            import solve as v;z=read(d/'amicable.json');A=np.array(z['A']);B=np.array(z['B']);X=np.array([[0,1],[1,0]]);J=np.array([[0,1],[-1,0]]);v.build(n,np.kron(J,A)+2*np.kron(np.eye(2,dtype=int),B),np.kron(X,A),read(path))
        else:raise RuntimeError('unknown R12 order')
    else:raise RuntimeError('unknown round')
    f=next((f for f in candidates if f.is_file()),None);need(f is not None,'constructor did not write rows');shutil.move(f,out)

if __name__=='__main__':
    if not __debug__: raise RuntimeError('Run without Python -O: upstream constructors use assertions')
    ap=argparse.ArgumentParser();ap.add_argument('n',type=int);ap.add_argument('output',type=Path);a=ap.parse_args();out=a.output.resolve();out.parent.mkdir(parents=True,exist_ok=True);out.unlink(missing_ok=True);build(a.n,out);need(out.stat().st_size==a.n*((a.n+7)//8),'packed size mismatch');print('BUILT',a.n,out,flush=True)
