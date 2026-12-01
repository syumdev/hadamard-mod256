import pathlib,json,numpy as np
from verify import words,corner,array,paley,seed_corner
from dyadic_verify import patch,skew
P=pathlib.Path(__file__).parent

def local_corner(rec):
 t,p=rec['t'],rec['p']
 if rec.get('kind')=='dyadic':
  A=skew(t);h=t//2;H=skew(h);S=H-np.eye(h,dtype=np.int8);w,v,z=[1-2*(m&1) for m in rec['masks']];I=np.eye(h,dtype=np.int8)
  B=np.block([[w*H,v*S+z*I],[v*S-z*I,w*H.T]])
 else:
  A=corner(t);B=array([np.array([[1-2*(m&1)]],dtype=np.int8) for m in rec['masks']],np.array([0]))
 assert np.array_equal(B.astype('int64')@B.T,t*np.eye(t,dtype='int64'))
 # explicit equivalence using the same signs and permutation procedure on the small matrix
 assert np.array_equal(seed_corner(B.copy(),A),A)
 return A

def make_patch(rec):
 if rec.get('kind')=='dyadic':return patch(rec,True)
 W,da,db,ra,rb,_=words(rec);p=rec['p'];b=rec['b'];R=(ra[:,None]*b+rb[None,:]).ravel();idx=(da[:,None,:,None]*b+db[None,:,None,:]).reshape(p,p)
 return array([w[idx].astype(np.int8) for w in W],R)

def expand(H,rec):
 t,p=rec['t'],rec['p'];A=local_corner(rec);assert len(H)%256==rec['residue'];H=seed_corner(H,A);K=make_patch(rec)
 X=np.block([[K,np.repeat(H[:t,t:],p,axis=0)],[np.repeat(H[t:,:t],p,axis=1),H[t:,t:]]]);assert np.all(np.abs(X)==1)
 # bring a certified t x t corner from the patch to the front for further growth
 n=len(X);idx=list(range(0,t*p,p));order=idx+[j for j in range(n) if j not in idx];X=X[order,:][:,order]
 return X

def main():
 D=json.load(open(P/'dyadic_verified.json'));rec=D['3004'];step={k:v for k,v in rec.items() if k not in ('N','s','seed')}
 chains=json.load(open(P/'closure_certificates.json'));chains['6332']={'seed':['I',4283],'s':4284,'steps':[step,step]};chains['12476']={'seed':['I',10427],'s':10428,'steps':[step,step]}
 for N,ch in chains.items():
  n=ch['s'];H=None
  for j,r in enumerate(ch['steps']):
   local_corner(r);assert n%256==r['residue'];n+=r['t']*(r['p']-1)
   if r.get('kind')=='dyadic':patch(r)
   else:words(r)
  assert n==int(N);print('PASS CHAIN CONDITIONS',N,flush=True)
  # Verify seed has the first corner explicitly using only the selected seed rows;
  # avoid materializing very large seeds unless doing a complete check.
  H=paley(ch['s'],*ch['seed']);A=local_corner(ch['steps'][0]);H=seed_corner(H,A);print('PASS SEED CORNER',N,flush=True)
  if N!='6332':continue
  for r in ch['steps']:H=expand(H,r)
  assert len(H)==int(N)
  for name,X in [('rows',H),('columns',H.T)]:np.packbits(X<0,axis=1,bitorder='little').tofile(P/f'{N}.{name}.packed')
 json.dump(chains,open(P/'all_chain_certificates.json','w'),indent=2)
if __name__=='__main__':main()
