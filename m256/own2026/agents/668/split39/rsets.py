# Allowed row-sum 4-tuples for the order-128 group in the split 167=39+128 (Lemma multigroup, M=256).
# Z_39 group: exact GS(156) quadruple, sum of squares 156, odd sums. r2_i = r1_i - c, sum(r1) == 2c (mod 128).
import itertools as it, json
types=[(11,5,3,1),(9,7,5,1),(7,7,7,3),(9,5,5,5)]
res={}
for T in types:
    for sg in it.product([1,-1],repeat=4):
        r1=[a*b for a,b in zip(T,sg)]; s=sum(r1)
        if s%4!=2 and s%4!=-2%4: continue
        for c in range(-167,168,2):
            if (s-2*c)%128: continue
            r2=[x-c for x in r1]
            if max(abs(x) for x in r2)>128: continue
            E=(sum(x*x for x in r2)-13212)
            assert E%256==0; E//=256
            key=tuple(sorted(r2))
            res.setdefault(key,set()).add((T,tuple(r1),c,E))
for k in sorted(res,key=lambda k:sum(x*x for x in k)):
    v=sorted(res[k])[0]; print(k, "E=",v[3], "via",v[1],"c=",v[2])
json.dump([list(k) for k in res],open("r2_allowed.json","w"))
