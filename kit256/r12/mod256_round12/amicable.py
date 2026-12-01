import numpy as np,itertools as it, json

def skew(n):
 H=np.ones((1,1),dtype=np.int64)
 while len(H)<n:H=np.block([[H,H],[-H.T,H.T]])
 return H-np.eye(n,dtype=np.int64)
def search(B,a,limit=100000):
 n=len(B);R=[]
 for ids in it.combinations(range(n),a):
  for signs in it.product([-1,1],repeat=a):
   v=np.zeros(n,dtype=np.int64);v[list(ids)]=signs;R.append(v)
 R=np.array(R);T=R@B.T;G=R@R.T;cnt=0;chosen={}
 def dfs(dom):
  nonlocal cnt
  cnt+=1
  if len(chosen)==n:return True
  k=min((i for i in range(n) if i not in chosen),key=lambda j:len(dom[j]))
  for idx in dom[k]:
   chosen[k]=idx;d=dom.copy();ok=True
   for j in range(n):
    if j in chosen:continue
    q=d[j];q=q[(G[idx,q]==0)&(T[q,k]==T[idx,j])];d[j]=q
    if len(q)==0:ok=False;break
   if ok and dfs(d):return True
   del chosen[k]
   if cnt>limit:return False
  return False
 dom=[np.arange(len(R)) for _ in range(n)];print('search',n,a,len(R),flush=True)
 if dfs(dom):
  A=R[[chosen[i] for i in range(n)]];print('FOUND',cnt,A.tolist(),flush=True);return A
 print('failed',cnt,flush=True)
if __name__=='__main__':
 B=skew(8);A=search(B,4);print('B',B.tolist());
 if A is not None:json.dump({'A':A.tolist(),'B':B.tolist()},open('amicable.json','w'))
