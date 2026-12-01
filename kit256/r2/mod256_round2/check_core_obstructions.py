from itertools import product
for N in (2876,3004):
 a=N%256
 cases=[(b,t) for b in range(2,N//(a-2)+1) for t in range(b+1) if b*(a-1)-t<=N and (N-b*(a-1)+t)%256==0]
 print(N,cases)
 if N==3004 and cases!=[(12,8)]:raise ValueError('ledger')
for di,dj in [(1,1),(1,2),(2,2)]:
 u=4-(di==1)-(dj==1);v=8-(di==2)-(dj==2)
 for x,y,s in product(range(-u,u+1,2),range(-v,v+1),range(-di-dj,di+dj+1)):
  if (187*x+186*y-s)%256==0 and x+y!=0:raise ValueError(('cross',di,dj,x,y,s))
for x,y in product(range(-4,5,2),range(-7,8)):
 if (187*x+186*y)%256==0 and x+y!=0:raise ValueError(('diagonal',x,y))
print('3004 mixed-core arithmetic PASS')
