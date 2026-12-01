import numpy as np, sympy as sp,json,pathlib,sys
from solve import corner,need
from base import group,array
P=pathlib.Path(__file__).parent
n=5884;s=764;t=10;p=513

def seed():
 q=191;e=10;g=int(sp.primitive_root(q));c=np.zeros(q,dtype=int);v=1
 for j in range(q-1):c[v]=j%e+1;v=v*g%q
 masks=[0,152,222,1718];W=np.array([1-2*((m>>c)&1) for m in masks],dtype=np.int64)
 C=np.array([np.sum(W*np.roll(W,j,axis=1)) for j in range(q)]);need(C[0]==4*q and np.all(C[1:]%256==0),'seed autocorr');print('seed masks',masks,'root',g,'hist',np.unique(C[1:],return_counts=True),flush=True)
 x=np.arange(q);idx=(x[None,:]-x[:,None])%q;H=array([w[idx].astype(np.int8) for w in W],(-x)%q);need(H.shape==(s,s),'seed shape');return H

def build(rec=None):
 H=seed();d9,c9,r9=group(9);B=np.ones((10,10),dtype=np.int64);B[0,0]=0;B[1:,1:]=np.where(c9[d9]==0,0,np.where(c9[d9]==1,1,-1));need(np.array_equal(B@B.T,9*np.eye(t,dtype=int)),'B gram');need(np.array_equal(B.T@B,9*np.eye(t,dtype=int)),'B col gram')
 da,ca,ra=group(19);db,cb,rb=group(27);chi=lambda c:np.where(c==0,0,np.where(c==1,1,-1));D=np.where(ca[:,None]!=0,chi(ca)[:,None],chi(cb)[None,:]).ravel();idx=(da[:,None,:,None]*27+db[None,:,None,:]).reshape(p,p);rev=(ra[:,None]*27+rb).ravel();need(np.array_equal(D,-D[rev]) and D.sum()==0,'skew word');W=D.copy();W[0]=1;need(np.all(abs(W)==1),'binary word');perms=idx # shift sign doesn't matter for scalar
 C=np.array([W@W[perm] for perm in perms]);need(np.all((p-C[1:]-28)%256==0),'local Gram multiplier');print('W correlations',np.unique(C[1:],return_counts=True),flush=True)
 rec=corner(H,B,tries=30000) if rec is None else rec;rows,cols,rs,cs=[rec[k] for k in ['rows','cols','rs','cs']];H[rows]*=np.array(rs,dtype=np.int8)[:,None];H[:,cols]*=np.array(cs,dtype=np.int8)[None,:];H=H[np.ix_(rows+[i for i in range(s) if i not in set(rows)],cols+[i for i in range(s) if i not in set(cols)])];A=H[:t,:t].astype(np.int64);need(np.all((B==0)|(B==A)),'corner signs');print('corner',rec['attempt'],flush=True)
 K=np.repeat(A[None],p,axis=0);ii,jj=np.nonzero(B);K[:,ii,jj]=W[:,None]*B[ii,jj];need(np.all(abs(K)==1) and np.all((K.sum(0)-A)%256==0),'binary and constant');I=np.eye(t,dtype=int)
 # actual row and column correlations use additive translation not arbitrary reversal. idx rows are x -> x-i.
 for T,A0 in [(K,A),(K.transpose(0,2,1),A.T)]:
  for j in range(p):
   G=np.einsum('gik,gjk->ij',T,T[idx[j]]);tar=A0@A0.T-s*I+(s*I if j==0 else 0);need(np.all((G-tar)%256==0),'Gram shift '+str(j))
 print('PASS local shifts',flush=True);Kbig=K[idx].transpose(2,0,3,1).reshape(t*p,t*p).astype(np.int8);out=np.block([[Kbig,np.repeat(H[:t,t:],p,axis=0)],[np.repeat(H[t:,:t],p,axis=1),H[t:,t:]]]);need(out.shape==(n,n) and np.all(abs(out)==1),'full matrix')
 for name,Z in [('rows',out),('columns',out.T)]:np.packbits(Z<0,axis=1,bitorder='little').tofile(P/f'{n}.{name}.packed')
 json.dump(rec,open(P/'5884.json','w'),indent=2);print('BUILT',n,flush=True)
if __name__=='__main__':build(json.load(open(P/'5884.json')) if '--replay' in sys.argv else None)
