import math, itertools as it
L=1661
U=[u for u in range(1,L) if math.gcd(u,L)==1]
def gen(gens):
    S={1}; fr=[1]
    while fr:
        x=fr.pop()
        for g in gens:
            y=x*g%L
            if y not in S: S.add(y); fr.append(y)
    return frozenset(S)
cyc={}
for g in U:
    H=gen([g]); cyc.setdefault(H,g)
subs=dict(cyc)
cl=list(cyc.items())
for (H1,g1),(H2,g2) in it.combinations(cl,2):
    H=gen([g1,g2])
    subs.setdefault(H,(g1,g2))
def ncats(H):
    seen=set(); c=0
    for x in range(L):
        if x not in seen:
            for h in H: seen.add(x*h%L)
            c+=1
    return c
res=[]
for H,g in subs.items():
    res.append((ncats(H),len(H),(L-1) in H,str(g)))
res.sort()
for r in res:
    if r[0]<=40: print(r)
