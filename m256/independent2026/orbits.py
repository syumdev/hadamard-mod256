import sys, numpy as np, math, itertools as it
from search import *
RES=[156,204,124,108,220,140,236]

def units(n): return [u for u in range(1,n) if math.gcd(u,n)==1]
def gen_subgroup(n, gens):
    S={1}; frontier=[1]
    while frontier:
        x=frontier.pop(); 
        for g in gens:
            y=x*g%n
            if y not in S: S.add(y); frontier.append(y)
    return frozenset(S)
def orbit_cats(n, H):
    cat=-np.ones(n,dtype=np.int64); c=0
    for x in range(n):
        if cat[x]<0:
            for h in H: cat[x*h%n]=c
            c+=1
    return cat
def subgroups(n, maxcats):
    U=units(n); seen=set(); out=[]
    for g in U:
        H=gen_subgroup(n,[g])
        if H in seen: continue
        seen.add(H)
    # also two-generator subgroups
    base=list(seen)
    for H1,H2 in it.combinations(base,2):
        H=gen_subgroup(n,list(H1)[:1]+[min(H2-{1})] if len(H2)>1 else list(H1)[:1])
        seen.add(gen_subgroup(n, sorted(H1)[:]+sorted(H2)[:]) if len(H1)*len(H2)<5000 else H)
    for H in seen:
        cat=orbit_cats(n,H); c=int(cat.max())+1
        if 2<=c<=maxcats: out.append((c,H,cat))
    out.sort(key=lambda z:z[0])
    return out

if __name__=='__main__':
    ns=[int(x) for x in sys.argv[1].split(',')]
    maxc=int(sys.argv[2]) if len(sys.argv)>2 else 20
    results=[]
    for n in ns:
        G=Group([n])
        subs=subgroups(n,maxc)
        print(n,'subgroups with <=',maxc,'orbits:',[s[0] for s in subs],flush=True)
        for c,H,cat in subs:
            found,_=search(G,cat,RES,ranks=(2,4) if c<=int(sys.argv[3] if len(sys.argv)>3 else 13) else (2,),label=f'Z{n} |H|={len(H)} c={c}')
            for (t,a),m in found.items():
                ws=[word_from_mask(cat,b) for b in m]
                ok,info=verify_words(G,ws,t,a)
                print('FOUND',n,len(H),c,t,a,m,ok,flush=True)
                results.append(dict(n=n,H=sorted(H),t=t,a=a,masks=m,ok=ok))
    import json; json.dump(results,open(f'orbit_results_{sys.argv[1].replace(",","_")}.json','w'))
