import json,collections,itertools,gzip
R=[n for n in json.load(open('prior_remaining_orders.json')) if n not in (3820,10444,12692)]+[2452,6636,8140];D=collections.defaultdict(dict);residues={n%256 for n in R};lim=max(R)//4
def sig(r):return tuple(sorted(min(x%256,(-x)%256) for x in r))
for line in gzip.open('../mod256_round4/pair_catalog.txt.gz','rt'):
 a=line.split();m,desc,n=int(a[0]),a[1],int(a[2]);
 if n not in residues or m>lim:continue
 masks=list(map(int,a[3:7]));r=list(map(int,a[7:11]));D[n,m][sig(r)]=(desc,masks,r)
for n in residues:D[n,1][(1,1,1,1)]=('1,1',[0]*4,[1]*4)
res={}
for N in R:
 n=N%256;L=N//4
 for m in range(1,L//2+1):
  p=L-m
  if (n,m) not in D or (n,p) not in D:continue
  for desc,masks,rv in D[n,m].values():
   for signs in itertools.product([-1,1],repeat=4):
    r=[x*y for x,y in zip(rv,signs)]
    for c in range(-sum(r)//2%64,256,64):
     s=[x+c for x in r];b=D[n,p].get(sig(s))
     if b is None:continue
     ds,ms,rs=b
     for perm in itertools.permutations(range(4)):
      if not all((rs[j]-t)%256==0 or (-rs[j]-t)%256==0 for j,t in zip(perm,s)):continue
      sg=[1 if (rs[j]-t)%256==0 else -1 for j,t in zip(perm,s)];sreal=[rs[j]*z for j,z in zip(perm,sg)]
      res[N]=dict(m=m,p=p,A=dict(desc=desc,masks=masks,signs=signs),B=dict(desc=ds,masks=[ms[j] for j in perm],signs=sg),r=r,s=sreal);print('FOUND',N,res[N],flush=True);break
     if N in res:break
    if N in res:break
   if N in res:break
  if N in res:break
print('total',len(res));json.dump(res,open('pair_extended.json','w'),indent=2)
