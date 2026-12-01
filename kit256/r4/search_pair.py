import json,collections,itertools,pathlib,sys
root=pathlib.Path(__file__).parent
R=json.load(open(root/'prior_remaining_orders.json')); D=collections.defaultdict(dict)
def sig(r):return tuple(sorted(min(x%256,(-x)%256) for x in r))
for line in open(sys.argv[1]):
 a=line.split()
 if len(a)!=11:continue
 m,desc,n=int(a[0]),a[1],int(a[2]);masks=list(map(int,a[3:7]));r=list(map(int,a[7:11]));D[n,m][sig(r)]=(desc,masks,r)
for n in R:D[n%256,1][(1,1,1,1)]=('1,1',[0]*4,[1]*4)
res={}
for N in R:
 n=N%256;L=N//4
 for m in range(1,L):
  p=L-m
  if (n,m) not in D or (n,p) not in D:continue
  for desc,masks,rv in D[n,m].values():
   for signs in itertools.product([-1,1],repeat=4):
    r=[x*y for x,y in zip(rv,signs)];s=[x-sum(r)//2 for x in r]
    b=D[n,p].get(sig(s))
    if b is None:continue
    ds,ms,rs=b
    for perm in itertools.permutations(range(4)):
     if not all((rs[j]-t)%256==0 or (-rs[j]-t)%256==0 for j,t in zip(perm,s)):continue
     sg=[1 if (rs[j]-t)%256==0 else -1 for j,t in zip(perm,s)];sreal=[rs[j]*z for j,z in zip(perm,sg)]
     res[N]=dict(m=m,p=p,A=dict(desc=desc,masks=masks,signs=signs),B=dict(desc=ds,masks=[ms[j] for j in perm],signs=sg),r=r,s=sreal);print('FOUND',N,res[N],flush=True);break
    if N in res:break
   if N in res:break
  if N in res:break
print('total',len(res));json.dump(res,open(root/'pair_certificates.json','w'),indent=2)
