#!/usr/bin/env python3
"""Negative and agreement tests for the kit's packed adapter (packed_check.cpp, mod 256 only),
judged against our mhcheck --packed. No assert statements (python -O safe)."""
import json, os, subprocess, sys, tempfile
import numpy as np
HERE = os.path.dirname(os.path.abspath(__file__))
AD = os.path.join(HERE, "packed_check")
CPP = os.path.join(HERE, "..", "..", "verifier", "build", "mhcheck")
fails = []
def check(c, m):
    if not c: fails.append(m); print("FAIL:", m)
def sylvester(k):
    H = np.array([[1]])
    for _ in range(k): H = np.block([[H, H], [H, -H]])
    return H
def paley1(q):
    sq = {(x*x) % q for x in range(1, q)}
    chi = lambda a: 0 if a % q == 0 else (1 if a % q in sq else -1)
    S = np.zeros((q+1, q+1), dtype=np.int64); S[0, 1:] = 1; S[1:, 0] = -1
    S[1:, 1:] = [[chi(j-i) for j in range(q)] for i in range(q)]
    return S + np.eye(q+1, dtype=np.int64)
td = tempfile.mkdtemp()
def pk(H, name):
    p = os.path.join(td, name); np.packbits(np.asarray(H) < 0, axis=1, bitorder="little").tofile(p); return p
def adapter(p, n):
    j = os.path.join(td, "a.json"); r = subprocess.run([AD, str(n), p, "2", j], capture_output=True, text=True)
    return r.returncode, (json.load(open(j)) if r.returncode in (0, 1) else None)
def ours(p, n):
    j = os.path.join(td, "o.json"); r = subprocess.run([CPP, p, "--packed", str(n), "-m", "256", "--hist", "--json", j], capture_output=True, text=True)
    return r.returncode, (json.load(open(j)) if r.returncode in (0, 1) else None)
def body(r): return {k: r[k] for k in ("n", "moduli", "rows", "columns", "pass")}
rng = np.random.default_rng(5)
cases = {"sylvester64": sylvester(6), "paley108": paley1(107), "rand13": rng.choice([-1, 1], (13, 13)),
         "rand100": rng.choice([-1, 1], (100, 100)), "one": np.array([[1]])}
H = sylvester(7); H[3, 77] *= -1; cases["flip128"] = H
# rows pass mod 256 but columns fail: search 4x4 blocks scaled is impossible at 256 for tiny n;
# use rows-orthogonal construction: exact Hadamard rows with a column permutation does not break columns,
# so build a row-orthogonal mod-256 example by brute force at n = 260 from Sylvester-like structure is costly;
# instead test orientation at n where row gcd differs from column gcd (random search on structured matrices).
for name, H in cases.items():
    n = len(H); p = pk(H, name + ".packed")
    ca, ra = adapter(p, n); co, ro = ours(p, n)
    check(ca == co, f"{name}: exit adapter {ca} vs ours {co}")
    if ra and ro: check(body(ra) == body(ro), f"{name}: adapter report differs from mhcheck")
# malformed: short, long, padding, wrong order
H = paley1(11); raw = np.packbits(H < 0, axis=1, bitorder="little")
for name, data, n in [("short", raw.tobytes()[:-1], 12), ("long", raw.tobytes() + b"\0", 12),
                      ("pad", (lambda r: (r.__setitem__((2, 1), r[2, 1] | 0x40), r)[1])(raw.copy()).tobytes(), 12),
                      ("order13", raw.tobytes(), 13), ("order0", raw.tobytes(), 0)]:
    p = os.path.join(td, name); open(p, "wb").write(data)
    ca, _ = adapter(p, n); check(ca == 2, f"adapter accepted malformed {name} (exit {ca})")
# orientation: find a matrix whose row gcd and column gcd differ, confirm both tools report each side
found = None
for _ in range(20000):
    n = 8; H = rng.choice([-1, 1], (n, n))
    G = H @ H.T; C = H.T @ H
    if np.all((G - n*np.eye(n)) % 4 == 0) and not np.all((C - n*np.eye(n)) % 4 == 0): found = H; break
check(found is not None, "no orientation example")
if found is not None:
    p = pk(found, "orient.packed"); ca, ra = adapter(p, 8); co, ro = ours(p, 8)
    check(ra and ro and body(ra) == body(ro), "orientation example: reports differ")
    check(ra["rows"]["gcd"] != ra["columns"]["gcd"] or ra["rows"]["moduli"] != ra["columns"]["moduli"], "orientation sides identical")
print("ALL ADAPTER TESTS PASSED" if not fails else f"{len(fails)} FAILURES"); sys.exit(1 if fails else 0)
