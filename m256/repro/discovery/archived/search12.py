import numpy as np,itertools as it,json
q=11;v=np.arange(q);chi=np.array([0]+[1 if pow(j,5,q)==1 else -1 for j in range(1,q)]);B=np.ones((12,12),dtype=np.int64);B[0,0]=0;B[1:,0]=-1;B[1:,1:]=chi[(v[None,:]-v[:,None])%q];print('B gram',np.unique(B@B.T),flush=True)
n=len(B);R=[]
for ids in it.combinations(range(n),4):
 for signs in it.product([-1,1],repeat=4):
  v=np.zeros(n,dtype=np.int8);v[list(ids)]=signs;R.append(v)
R=np.array(R,dtype=np.int8);T=R@B.T;cnt=0;chosen={};limit=200000
rng=np.random.default_rng(256)
def dfs(dom):
 global cnt
 cnt+=1
 if len(chosen)==n:return True
 k=min((i for i in range(n) if i not in chosen),key=lambda j:len(dom[j]))
 for idx in dom[k]:
  chosen[k]=idx;d=dom.copy();ok=True
  for j in range(n):
   if j in chosen:continue
   q=d[j];q=q[(T[q,k]==T[idx,j])];q=q[(R[q]@R[idx])==0];d[j]=q
   if len(q)==0:ok=False;break
  if ok and dfs(d):return True
  del chosen[k]
  if cnt>limit:return False
 return False
D=[rng.permutation(len(R)) for i in range(n)]
if dfs(D):
 A=R[[chosen[i] for i in range(n)]];print('FOUND',cnt,flush=True);print(A.tolist());json.dump({'A':A.tolist(),'B':B.tolist()},open('amicable12.json','w'))
else:print('FAILED',cnt)
