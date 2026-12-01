#!/usr/bin/env python3
"""Parse the math74 M(...) recipes of the remaining classical orders into input trees."""
import json, re, sys
from pathlib import Path
from sympy import factorint
H = Path(__file__).resolve().parents[2]
rec = json.load(open(H / 'm256/classical/math74_recipes.json'))
d = json.load(open(H / 'lean/data/remaining_by_family.json'))
rem = sorted({int(x) for v in d['families'].values() for x in (v if isinstance(v, list) else v.get('orders', []))})
def pp(q):
    f = factorint(q); return (int(list(f)[0]), int(list(f.values())[0])) if len(f) == 1 else None
def parse(s):
    s = s.strip()
    m = re.fullmatch(r'(\w+)\((.*)\)', s)
    if not m: return int(s)
    head, body = m.group(1), m.group(2)
    args, depth, cur = [], 0, ''
    for ch in body:
        if ch == ',' and depth == 0: args.append(cur); cur = ''; continue
        depth += ch == '('; depth -= ch == ')'; cur += ch
    args.append(cur)
    return [head] + [parse(a) for a in args]
def order(t):
    h = t[0]
    if h in ('P1', 'P2'): return t[1]
    if h == 'S': return t[1]
    if h == 'K': return order(t[1]) * order(t[2])
    if h == 'W': return 4 * t[1]
    if h == 'G':
        x = t[1]
        if x[0] in ('T', 'A'):
            base = x[1]
            if len(t) == 3: return 4 * base * t[2][1]
            return 4 * base
        if x[0] == 'B': return 4 * (x[1] + x[2])
    if h == 'M': return 4 * (order(t[1]) + 1)
    raise ValueError(t)
def leaf_ok(t):
    h = t[0]
    if h == 'P1':
        r = pp(t[1] - 1); return r is not None and (t[1] - 1) % 4 == 3
    if h == 'P2':
        r = pp(t[1] // 2 - 1); return t[1] % 2 == 0 and r is not None and (t[1] // 2 - 1) % 4 == 1
    return True
out = []
for n in rem:
    r = rec.get(str(n))
    if not r or not r.startswith('M('): continue
    t = parse(r)
    rec_ = {'order': n, 'recipe': r, 'tree': t}
    if t[0] == 'M':
        q = n // 4
        rec_.update(q=q, pp=pp(q), q_mod4=q % 4, input_order=order(t[1]), consistent=order(t) == n)
    out.append(rec_)
json.dump(out, open('plan.json', 'w'), indent=1)
for o in out: print(o['order'], o['recipe'], o.get('q'), o.get('pp'), o.get('q_mod4'), o.get('input_order'), o.get('consistent'))
