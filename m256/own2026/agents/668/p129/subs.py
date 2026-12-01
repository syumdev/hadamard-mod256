import math, itertools as it
m=129
U=[x for x in range(1,m) if math.gcd(x,m)==1]
subs=set()
def gen(gs):
    H={1};fr=[1]
    while fr:
        y=fr.pop()
        for g in gs:
            z=y*g%m
            if z not in H:H.add(z);fr.append(z)
    return frozenset(H)
for a in U:
    for b in U: subs.add(gen([a,b]))
for H in sorted(subs,key=len):
    seen=set();orbs=[]
    for x in range(m):
        if x in seen: continue
        o={x*h%m for h in H};seen|=o;orbs.append(o)
    Hm=gen(list(H)+[m-1]);seen=set();cls=[]
    for x in range(1,m):
        if x in seen: continue
        o={x*h%m for h in Hm};seen|=o;cls.append(o)
    print(len(H), len(orbs), len(cls), (m-1) in H, sorted(H)[:6])
