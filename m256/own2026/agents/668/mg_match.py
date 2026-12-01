"""Stage 2: combine per-group row-sum tuples (groups_c*.jsonl) into a full Lemma-A certificate
shape: k groups (k=2,3) with sizes summing to 167 satisfying P2/P3 mod 256. Prints matches."""
import sys, json, itertools as it
M = 256; L = 167
recs = [json.loads(l) for l in open(sys.argv[1])]
T = {}
for r in recs:
    if r["tuples"]:
        T.setdefault(r["m"], set()).update(tuple(t) for t in r["tuples"])
ms = sorted(T); print("sizes with P1 solutions:", len(ms), ms)
def red(x): x %= M; return x - M if x >= 128 else x
def signed(t):
    for sg in it.product((1, -1), repeat=4):
        yield tuple(s * x for s, x in zip(sg, t))
def comp(r1, m):  # all c such that |r1 - c| (as multiset of abs, reduced) in T[m]
    res = []
    for t in T[m]:
        for x in t:
            for c in {red(r1[0] - x), red(r1[0] + x)}:
                v = tuple(sorted(abs(red(a - c)) for a in r1))
                if v == t: res.append(c)
    return set(res)
def p3(ra, rb, mc): return (sum(ra) + sum(rb) + 4 * mc) % M == 0
found = 0
for k in tuple(int(x) for x in sys.argv[2].split(",")):
    for parts in it.combinations_with_replacement(ms, k):
        if sum(parts) != L: continue
        m1 = parts[0]
        ok = False
        for t1 in T[m1]:
            for r1 in signed(t1):
                cs = [comp(r1, m) for m in parts[1:]]
                if any(not c for c in cs): continue
                for choice in it.product(*cs):
                    rows = [r1] + [tuple(red(a - c) for a in r1) for c in choice]
                    good = all(p3(rows[a], rows[b], L - parts[a] - parts[b]) for a in range(k) for b in range(a + 1, k))
                    if good:
                        print("MATCH", parts, rows, flush=True); ok = True; found += 1; break
                if ok: break
            if ok: break
print("matches:", found)
