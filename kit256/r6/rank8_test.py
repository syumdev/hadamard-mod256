exec(open('/mnt/data/mod256_round6/patch_search.py').read().split('results={};patches=[]')[0])
for p in range(129, max(orders)//8+1,128):
 for a in sp.divisors(p):
  b=p//a
  if a<3 or a>b or not power(a) or not power(b):continue
  D=catalogs(a,b,128); neg=[3*(0 if i==0 else 3-i if a%4==3 else i)+(0 if j==0 else 3-j if b%4==3 else j) for i,j in it.product(range(3),repeat=2)]
  for r in [1,129]:
   S={s:m for (rr,s),m in D.items() if rr==r and all((m>>i&1)==(m>>neg[i]&1) for i in range(9))}
   if not S:continue
   # pair dictionary, quadruple dictionary, opposite shape and target sum
   P={tuple((x+y)%256 for x,y in zip(s,z)):[m,k] for (s,m),(z,k) in it.combinations_with_replacement(S.items(),2)}
   if len(P)>2000:continue
   Q={tuple((x+y)%256 for x,y in zip(s,z)):m+k for (s,m),(z,k) in it.combinations_with_replacement(P.items(),2)}
   for n in sorted(set(x%256 for x in orders)):
    for s,m in Q.items():
     z=tuple((8-n-x)%256 for x in s)
     if z in Q:print('R8',p,a,b,n,r,m+Q[z],flush=True);break
