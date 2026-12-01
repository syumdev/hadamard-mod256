#!/usr/bin/env python3
"""Independent check of the M256 residue ledger, the 1003-order base set and the 32 couplings.

Pure Python integers, no numpy and none of the kit's checking code. Inputs:
  work/induction_ledger.csv, work/base_certificate_index.csv, work/exception_certificate_index.csv,
  work/UNIVERSAL256_PROOF.md (its residue table must agree with the CSV),
  reports/couplings.json (the exported P matrices).
Checks use if statements (no assert). Writes reports/ledger_couplings.json; exit 0 iff all pass.
"""
import csv
import json
import re
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
W = HERE / "work"
M = 256
errors = []


def need(cond, msg):
    if not cond:
        errors.append(msg)
        print("FAIL:", msg)


# ---------------------------------------------------------------- residue ledger
ledger = [{k: int(v) if k != "coupling" else v for k, v in r.items()} for r in csv.DictReader((W / "induction_ledger.csv").open())]
res = [r["residue"] for r in ledger]
need(sorted(res) == list(range(4, 256, 8)), "ledger residues are not exactly {4,12,...,252}")
need(len(set(res)) == 32, "duplicate residues")
rows = {}
for r in ledger:
    a, b, d, T, h = r["residue"], r["cores"], r["deleted"], r["threshold"], r["base_count"]
    need(d in (1, 2), f"a={a}: d={d} not in {{1,2}}")
    need(b >= 2, f"a={a}: b={b} < 2")
    need(a > d, f"a={a}: a <= d")
    need(T == b * (a - d), f"a={a}: T={T} != b(a-d)={b * (a - d)}")
    need(T - a == M * h, f"a={a}: T-a={T - a} != 256h={M * h}")
    need(h > 0, f"a={a}: h={h} not positive")
    # induction step arithmetic: (a+256j-d) + (b-1)(a-d) == a + 256(j+h) for all j (linear identity)
    need((a - d) + (b - 1) * (a - d) == a + M * h, f"a={a}: step identity fails")
    rows[a] = (b, d, T, h)

# residue table printed in the proof must agree with the CSV
proof = (W / "UNIVERSAL256_PROOF.md").read_text()
table = re.findall(r"^\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*(\d+)\s*\|\s*$", proof, re.M)
ptab = {int(a): (int(b), int(d), int(T), int(h)) for a, b, d, T, h in table if int(a) % 8 == 4 and int(a) < 256}
need(ptab == rows, f"proof table ({len(ptab)} rows) differs from induction_ledger.csv")

# base set B = {a + 256 j : j < h_a}
B = {}
for a, (b, d, T, h) in rows.items():
    for j in range(h):
        n = a + M * j
        need(n not in B, f"base sets overlap at {n}")
        B[n] = a
need(len(B) == 1003, f"|B| = {len(B)}, expected 1003")
need(max(B) == 45804, f"max B = {max(B)}, expected 45804")
need(all(n % 8 == 4 for n in B), "a base order is not 4 mod 8")

# the induction covers every n = 4 mod 8: n < T_a is in B; otherwise n - 256 h_a is a smaller
# member of the same class and >= a. Check the predecessor map on a long initial range.
for n in range(4, 200000, 8):
    a = n % M
    b, d, T, h = rows[a]
    if n < T:
        need(n in B, f"{n} < T but not in B")
        if n not in B:
            break
    else:
        pred = n - M * h
        need(a <= pred < n and pred % M == a, f"bad predecessor for {n}")

# base index partition
idx = list(csv.DictReader((W / "base_certificate_index.csv").open()))
orders = [int(r["order"]) for r in idx]
need(len(orders) == len(set(orders)) == 1003, "base index has duplicates or wrong length")
need(set(orders) == set(B), "base index order set differs from the ledger's B")
for r in idx:
    need(int(r["residue"]) == int(r["order"]) % M, f"index residue wrong at {r['order']}")
cls = {}
for r in idx:
    cls.setdefault(r["classification"], []).append(int(r["order"]))
counts = {k: len(v) for k, v in cls.items()}
need(counts == {"classical existence": 852, "initial modular": 24, "later modular": 127},
     f"classification counts {counts}")
exc = [int(r["order"]) for r in csv.DictReader((W / "exception_certificate_index.csv").open())]
need(len(exc) == 127 and set(exc) == set(cls.get("later modular", [])),
     "exception index differs from the later-modular orders")

# ---------------------------------------------------------------- couplings
cj = json.loads((HERE / "reports" / "couplings.json").read_text())
need(len(cj) == 32 and sorted(z["residue"] for z in cj) == list(range(4, 256, 8)), "couplings: wrong rows")
coup = []
for z in cj:
    a, b, d = z["residue"], z["b"], z["d"]
    rec = {"residue": a, "b": b, "d": d, "source": z["source"], "ok": False}
    need((b, d) == rows[a][:2], f"coupling a={a}: (b,d)=({b},{d}) differs from ledger {rows[a][:2]}")
    P = z.get("P")
    if P is None:
        need(False, f"coupling a={a}: no matrix")
        coup.append(rec)
        continue
    m = b * d
    good = len(P) == m and all(len(r) == m for r in P)
    need(good, f"coupling a={a}: shape")
    if good:
        good &= all(v in (-1, 0, 1) for r in P for v in r)
        need(good, f"coupling a={a}: alphabet")
        sk = all(P[i][j] == -P[j][i] for i in range(m) for j in range(m))
        need(sk, f"coupling a={a}: not skew")
        nz = [[j for j in range(m) if P[i][j]] for i in range(m)]
        gram = all(sum(P[i][k] * P[j][k] for k in set(nz[i]) & set(nz[j])) == ((b - 1) if i == j else 0)
                   for i in range(m) for j in range(m))
        need(gram, f"coupling a={a}: P P^T != (b-1) I")
        blocks = True
        for I in range(b):
            for J in range(b):
                blk = [[P[I * d + x][J * d + y] for y in range(d)] for x in range(d)]
                rs = [sum(abs(v) for v in r) for r in blk]
                cs = [sum(abs(blk[x][y]) for x in range(d)) for y in range(d)]
                want = 0 if I == J else 1
                if not (all(v == want for v in rs) and all(v == want for v in cs)):
                    blocks = False
        need(blocks, f"coupling a={a}: block supports are not zero-diagonal signed permutations")
        rec["ok"] = good and sk and gram and blocks
    coup.append(rec)

report = {"residues": 32, "base_orders": len(B), "max_base": max(B), "classification_counts": counts,
          "couplings_ok": sum(r["ok"] for r in coup), "couplings": coup, "errors": errors,
          "ledger": {str(a): dict(zip(("b", "d", "T", "h"), v)) for a, v in sorted(rows.items())}}
(HERE / "reports" / "ledger_couplings.json").write_text(json.dumps(report, indent=1) + "\n")
print(f"residues 32, |B|={len(B)}, max={max(B)}, classes {counts}, couplings ok {report['couplings_ok']}/32")
print("ALL PASS" if not errors else f"{len(errors)} FAILURES")
sys.exit(1 if errors else 0)
