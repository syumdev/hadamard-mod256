"""Exact certificate replay, no discovery files or web needed. Python 3 + numpy."""
import argparse,json,numpy as np
from pathlib import Path
from product import make,scalar_corr,quat_corr
root=Path(__file__).parent

def require(ok,msg):
 if not bool(ok):raise ValueError(msg)

def verify(n,cert):
 t=np.array(cert['T'],dtype=np.int64);w=np.array(cert['W'],dtype=np.int64)
 p,q=len(t),len(w);require(n==4*p*q and np.gcd(p,q)==1,'order and CRT')
 require(t.shape==(p,4) and np.all(np.abs(t).sum(axis=1)==1),'signed unit T')
 require(w.shape==(q,4) and np.all(np.abs(w)==1),'binary W')
 a,b=quat_corr(t,False),quat_corr(w,True)
 require(np.all(a[1:,0]%64==0) and np.all(b[1:,0]%256==0),'scalar factor conditions')
 require(np.all((a[1:,1:]@b[1:,1:].T)%256==0),'quaternion cross condition')
 v=make(t,w);require(np.all(np.abs(v)==1),'binary product')
 c=scalar_corr(v);require(c[0]==n and np.all(c[1:]%256==0),'combined cyclic correlations')
 h={str(int(x)):int(k) for x,k in zip(*np.unique(c[1:],return_counts=True))};require(h==cert['correlation_histogram'],'histogram')
 print('LOCAL PASS',n,'lengths',p,q,'nonzero shifts',len(c)-1,'histogram',h,flush=True);return v.T.astype(np.int8)

def packed(n,words):
 L=n//4; j=np.arange(L);ix=(j[None,:]-j[:,None])%L;rev=(-j)%L
 A,B,C,D=[w[ix] for w in words];del ix
 H=np.block([[A,-B[:,rev],-C[:,rev],-D[:,rev]],[B[:,rev],A,-D.T[:,rev],C.T[:,rev]],[C[:,rev],D.T[:,rev],A,-B.T[:,rev]],[D[:,rev],-C.T[:,rev],B.T[:,rev],A]])
 require(H.shape==(n,n) and np.all(np.abs(H)==1),'matrix shape and signs')
 np.packbits(H<0,axis=1,bitorder='little').tofile(root/f'{n}.packed');np.packbits(H.T<0,axis=1,bitorder='little').tofile(root/f'{n}.columns.packed')

if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--write-packed',type=int);args=parser.parse_args()
 cs=json.loads((root/'product_certificates.json').read_text());
 for n,c in sorted(cs.items(),key=lambda z:int(z[0])):
  v=verify(int(n),c)
  if args.write_packed==int(n):packed(int(n),v)
