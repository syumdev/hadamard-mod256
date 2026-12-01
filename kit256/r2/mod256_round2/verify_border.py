#!/usr/bin/env python3
import argparse,collections,json,pathlib,sys,numpy as np
from coresearch import partitions
ROOT=pathlib.Path(__file__).resolve().parent

def check(n,desc,masks):
 m=n//4-1
 cats=next(c for c,d in partitions(m,24) if d==desc)
 W=1-2*((np.array(masks,dtype=np.int64)[:,None]>>cats)&1)
 r=W.sum(axis=1);C=[int(np.sum(W*np.roll(W,t,axis=1))) for t in range(1,m)]
 if not np.all((r-np.array([2,0,0,0]))%256==0) or not all((z+4)%256==0 for z in C):raise ValueError((n,r,collections.Counter(C)))
 print('LOCAL PASS',n,'sums',r.tolist(),'correlations',dict(sorted(collections.Counter(C).items())),flush=True)
 return W

def build(W):
 m=W.shape[1];j=np.arange(m);ix=(j[None,:]-j[:,None])%m;rev=(-j)%m
 A,B,C,D=[w[ix].astype(np.int8) for w in W]
 G=np.block([[A,-B[:,rev],-C[:,rev],-D[:,rev]],[B[:,rev],A,-D.T[:,rev],C.T[:,rev]],[C[:,rev],D.T[:,rev],A,-B.T[:,rev]],[D[:,rev],-C.T[:,rev],B.T[:,rev],A]])
 F=np.array([[1,1,1,1],[1,-1,1,-1],[1,1,-1,-1],[1,-1,-1,1]],dtype=np.int8);K=2*np.eye(4,dtype=np.int8)-np.ones((4,4),dtype=np.int8);E=-(K@F.T)//2
 H=np.block([[K,np.repeat(E,m,axis=1)],[np.repeat(F,m,axis=0),G]])
 if H.shape!=(4*m+4,4*m+4) or not np.all(abs(H)==1):raise ValueError('shape/binary')
 return H

def main():
 p=argparse.ArgumentParser();p.add_argument('--write-packed',type=int);a=p.parse_args()
 for n,g in json.load(open(ROOT/'border_certificates.json')).items():
  n=int(n);W=check(n,g['desc'],g['masks'])
  if a.write_packed==n:
   H=build(W);np.packbits(H<0,axis=1,bitorder='little').tofile(ROOT/f'{n}.packed');np.packbits(H.T<0,axis=1,bitorder='little').tofile(ROOT/f'{n}.columns.packed')
if __name__=='__main__':main()
