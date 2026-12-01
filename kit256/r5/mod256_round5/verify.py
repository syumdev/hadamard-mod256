import json,numpy as np, argparse
from pathlib import Path
root=Path(__file__).parent
def require(ok,msg):
 if not bool(ok):raise ValueError(msg)

def packed(n,words):
 L=n//4; j=np.arange(L);ix=(j[None,:]-j[:,None])%L;rev=(-j)%L
 A,B,C,D=[w[ix] for w in words];del ix
 H=np.block([[A,-B[:,rev],-C[:,rev],-D[:,rev]],[B[:,rev],A,-D.T[:,rev],C.T[:,rev]],[C[:,rev],D.T[:,rev],A,-B.T[:,rev]],[D[:,rev],-C.T[:,rev],B.T[:,rev],A]])
 require(H.shape==(n,n) and np.all(np.abs(H)==1),'matrix shape and signs')
 np.packbits(H<0,axis=1,bitorder='little').tofile(root/f'{n}.packed');np.packbits(H.T<0,axis=1,bitorder='little').tofile(root/f'{n}.columns.packed')


def replay(c):
 p,e,g=c['p'],c['e'],c['primitive_root']; x=1; cat=np.zeros(p,dtype=np.int64); seen=set()
 for j in range(p-1):
  require(x not in seen and x!=0,'primitive root');seen.add(x);cat[x]=1+j%e;x=x*g%p
 require(x==1 and len(seen)==p-1,'primitive root cycle')
 W=np.array([1-2*((mask>>cat)&1) for mask in c['masks']],dtype=np.int64);n=4*p
 require(c['order']==n and W.shape==(4,p) and np.all(np.abs(W)==1),'shape and signs')
 corr=np.array([np.sum(W*np.roll(W,t,axis=1)) for t in range(p)])
 require(corr[0]==n and np.all(corr[1:]%256==0),'cyclic correlations')
 hist={str(int(v)):int(k) for v,k in zip(*np.unique(corr[1:],return_counts=True))}
 require(hist==c['correlation_histogram'] and W.sum(axis=1).tolist()==c['row_sums'],'histogram and row sums')
 print('LOCAL PASS',n,'nonzero shifts',p-1,'histogram',hist,flush=True)
 return W.astype(np.int8)
if __name__=='__main__':
 parser=argparse.ArgumentParser();parser.add_argument('--write-packed',type=int);args=parser.parse_args()
 for c in json.load(open(root/'new_certificates.json')):
  W=replay(c)
  if args.write_packed==c['order']:packed(c['order'],W)
