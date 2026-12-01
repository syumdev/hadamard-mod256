#!/usr/bin/env python3
"""Test suite for mhcheck.cpp and mhcheck.py.

For each case, all three engines (C++, Python numpy, Python bigint) must agree on the full
JSON report, histogram included. Small cases are also compared with a naive reference that
forms H H^T entry by entry and tests every entry, diagonal included, against n*I mod M.
Checks use if statements, never assert, so the suite also runs under python -O.

Usage: run_tests.py [--big]   (--big adds the order-2876 mod-128 witness, which takes about 1 min)
"""
from __future__ import annotations

import json
import os
import random
import subprocess
import sys
import tempfile

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
CPP = os.path.join(ROOT, "build", "mhcheck")
PY = os.path.join(ROOT, "mhcheck.py")
WITNESS = os.path.join(ROOT, "..", "kit", "upstream", "mod128_2876_explicit.npz")

failures = []


def check(cond, msg):
    if not cond:
        failures.append(msg)
        print("  FAIL:", msg)


# ---------------------------------------------------------------- matrices

def sylvester(k):
    H = np.array([[1]], dtype=np.int64)
    for _ in range(k):
        H = np.block([[H, H], [H, -H]])
    return H


def paley1(q):  # q prime, q == 3 (mod 4): exact Hadamard of order q + 1
    sq = {(x * x) % q for x in range(1, q)}
    chi = lambda a: 0 if a % q == 0 else (1 if a % q in sq else -1)
    Q = np.array([[chi(j - i) for j in range(q)] for i in range(q)], dtype=np.int64)
    S = np.zeros((q + 1, q + 1), dtype=np.int64)
    S[0, 1:] = 1
    S[1:, 0] = -1
    S[1:, 1:] = Q
    return S + np.eye(q + 1, dtype=np.int64)


def j_minus_2i(n):  # off-diagonal inner products all equal n - 4
    return np.ones((n, n), dtype=np.int64) - 2 * np.eye(n, dtype=np.int64)


def naive_pass(H, M):
    n = len(H)
    for i in range(n):
        for j in range(n):
            v = sum(int(H[i][k]) * int(H[j][k]) for k in range(n))
            target = n if i == j else 0
            if (v != target) if M == 0 else ((v - target) % M != 0):
                return False
    return True


# ---------------------------------------------------------------- runners

def run(cmd):
    p = subprocess.run(cmd, capture_output=True, text=True, errors="replace")
    return p.returncode, p.stdout + p.stderr


def run_all(path, moduli, extra=(), key=None, engines=("cpp", "numpy", "bigint")):
    """Run C++, numpy and bigint engines; return (exit codes, parsed JSON reports)."""
    ms = [x for M in moduli for x in ("-m", str(M))]
    out = {}
    codes = {}
    with tempfile.TemporaryDirectory() as td:
        for eng in engines:
            j = os.path.join(td, eng + ".json")
            if eng == "cpp":
                cmd = [CPP, path, *ms, "--hist", "--json", j, *extra]
            else:
                cmd = [sys.executable, PY, path, *ms, "--engine", eng, "--hist", "--json", j, *extra]
                if key:
                    cmd += ["--key", key]
            codes[eng], log = run(cmd)
            with open(j) as f:
                out[eng] = json.load(f)
    return codes, out


def strip(r):
    return {k: v for k, v in r.items() if k not in ("engine", "file", "error")}


def agree(name, codes, out):
    check(len(set(codes.values())) == 1, f"{name}: exit codes differ {codes}")
    ref = strip(out["cpp"])
    for e in ("numpy", "bigint"):
        check(strip(out[e]) == ref, f"{name}: {e} report differs from C++")


def save_npy(path, H, dtype=np.int8, fortran=False):
    A = np.asarray(H, dtype=dtype)
    np.save(path, np.asfortranarray(A) if fortran else A, allow_pickle=False)


# ---------------------------------------------------------------- cases

def main():
    big = "--big" in sys.argv
    td = tempfile.mkdtemp()
    p = lambda name: os.path.join(td, name)
    allM = [0, 1, 2, 3, 4, 5, 6, 8, 12, 16, 32, 64, 128, 256, 512]

    print("[1] known matrices: verdicts, gcds and three-engine agreement")
    cases = {
        "sylvester16": (sylvester(4), 0),
        "sylvester64": (sylvester(6), 0),
        "paley12": (paley1(11), 0),
        "paley44": (paley1(43), 0),
        "paley108": (paley1(107), 0),
        "J-2I_8": (j_minus_2i(8), 4),
        "J-2I_16": (j_minus_2i(16), 12),
        "J-2I_36": (j_minus_2i(36), 32),
    }
    for name, (H, g) in cases.items():
        f = p(name + ".npy")
        save_npy(f, H)
        codes, out = run_all(f, allM)
        agree(name, codes, out)
        r = out["cpp"]
        check(r["rows"]["gcd"] == g and r["columns"]["gcd"] == g, f"{name}: gcd {r['rows']['gcd']} != {g}")
        for M in allM:
            want = (g % M == 0) if M else g == 0
            got = r["rows"]["moduli"][str(M)]["pass"] and r["columns"]["moduli"][str(M)]["pass"]
            check(got == want, f"{name}: mod {M} verdict {got}, expected {want}")
            if len(H) <= 44:
                check(naive_pass(H, M) == got, f"{name}: naive reference disagrees at mod {M}")
        print(f"  {name}: n={len(H)} gcd={r['rows']['gcd']} ok")

    print("[2] random +-1 matrices vs naive reference, moduli 0..20")
    rng = random.Random(20261126)
    for t in range(12):
        n = rng.choice([4, 6, 8, 12, 16])
        H = np.array([[rng.choice([1, -1]) for _ in range(n)] for _ in range(n)])
        f = p(f"rand{t}.npy")
        save_npy(f, H)
        Ms = list(range(0, 21))
        codes, out = run_all(f, Ms)
        agree(f"rand{t}", codes, out)
        for M in Ms:
            got = out["cpp"]["rows"]["moduli"][str(M)]["pass"]
            check(got == naive_pass(H, M), f"rand{t}: rows mod {M} disagrees with naive")
            colgot = out["cpp"]["columns"]["moduli"][str(M)]["pass"]
            check(colgot == naive_pass(H.T, M), f"rand{t}: columns mod {M} disagrees with naive")
    print("  ok")

    print("[3] single sign flip in an exact Hadamard matrix is caught")
    H = sylvester(6)
    H[17, 40] *= -1
    f = p("flip.npy")
    save_npy(f, H)
    codes, out = run_all(f, [0, 4, 128])
    agree("flip", codes, out)
    check(codes["cpp"] == 1, "flip: expected exit 1")
    check(out["cpp"]["rows"]["moduli"]["0"]["failing_pairs"] == 63, "flip: expected 63 failing row pairs")
    check(out["cpp"]["rows"]["gcd"] == 2, "flip: expected gcd 2")
    print("  ok")

    print("[4] input formats give identical reports")
    H = paley1(11)
    with open(p("pm.txt"), "w") as fh:
        fh.write("# Paley 12\n" + "\n".join("".join("+" if v == 1 else "-" for v in r) for r in H) + "\n")
    with open(p("ints.csv"), "w") as fh:
        fh.write("\n".join(",".join(str(int(v)) for v in r) for r in H) + "\n")
    with open(p("ints.txt"), "w") as fh:
        fh.write("\n".join(" ".join(str(int(v)) for v in r) for r in H) + "\n\n")
    save_npy(p("i8.npy"), H, np.int8)
    save_npy(p("i64f.npy"), H, np.int64, fortran=True)
    save_npy(p("be16.npy"), H, np.dtype(">i2"))
    np.savez(p("two.npz"), H=np.asarray(H, np.int8), other=np.zeros(3))
    reports = []
    for name, key in [("pm.txt", None), ("ints.csv", None), ("ints.txt", None), ("i8.npy", None),
                      ("i64f.npy", None), ("be16.npy", None)]:
        codes, out = run_all(p(name), [0, 128, 256])
        agree(name, codes, out)
        reports.append(strip(out["cpp"]))
    codes, out = run_all(p("two.npz"), [0, 128, 256], key="H", engines=("numpy", "bigint"))  # C++ reads .npy/text only
    check(strip(out["numpy"]) == reports[0] and strip(out["bigint"]) == reports[0], "npz --key: report differs")
    check(all(r == reports[0] for r in reports), "formats: reports differ between formats")
    print("  ok")

    print("[5] malformed inputs exit 2 in every engine")
    bad_inputs = {
        "nonsquare.txt": "+-+\n-+-\n",
        "zero.txt": "1 -1\n0 1\n",
        "two.txt": "1 2\n1 -1\n",
        "empty.txt": "# nothing\n",
        "token.txt": "1 x\n1 1\n",
        "ragged.txt": "++\n+\n",
    }
    for name, content in bad_inputs.items():
        with open(p(name), "w") as fh:
            fh.write(content)
    save_npy(p("three.npy"), [[1, 3], [1, -1]])
    np.save(p("float.npy"), np.ones((2, 2)), allow_pickle=False)
    np.save(p("obj.npy"), np.array([[1, -1], [1, 1]], dtype=object), allow_pickle=True)
    for name in list(bad_inputs) + ["three.npy", "float.npy", "obj.npy"]:
        c, _ = run([CPP, p(name), "-m", "4"])
        check(c == 2, f"{name}: C++ exit {c}, expected 2")
        for eng in ("numpy", "bigint"):
            c, log = run([sys.executable, PY, p(name), "-m", "4", "--engine", eng])
            check(c == 2, f"{name}: python/{eng} exit {c}, expected 2")
    c, _ = run([sys.executable, PY, p("two.npz"), "-m", "4"])
    check(c == 2, "npz with two arrays and no --key should exit 2")
    c, _ = run([CPP, p("two.npz"), "-m", "4"])
    check(c == 2, "C++ should reject npz with exit 2")
    c, _ = run([CPP, p("i8.npy"), "-m", "-4"])
    check(c == 2, "negative modulus should exit 2 (C++)")
    print("  ok")

    print("[6] --rows-only and exit codes")
    c, _ = run([CPP, p("i8.npy"), "-m", "0", "--rows-only"])
    check(c == 0, "rows-only exact Paley should exit 0")
    c, _ = run([sys.executable, PY, p("i8.npy"), "-m", "0", "--rows-only"])
    check(c == 0, "rows-only exact Paley should exit 0 (py)")
    c, _ = run([CPP, p("i8.npy")])
    check(c == 0, "no modulus requested: exit 0")
    print("  ok")

    print("[8] packed-row input (--packed N): agreement with .npy, malformed encodings, orientation")
    def save_packed(path, H):
        np.packbits(np.asarray(H) < 0, axis=1, bitorder="little").tofile(path)

    def run_packed(path, n, moduli):
        ms = [x for M in moduli for x in ("-m", str(M))]
        out, codes = {}, {}
        with tempfile.TemporaryDirectory() as td2:
            for eng in ("cpp", "numpy", "bigint"):
                j = os.path.join(td2, eng + ".json")
                if eng == "cpp":
                    cmd = [CPP, path, "--packed", str(n), *ms, "--hist", "--json", j]
                else:
                    cmd = [sys.executable, PY, path, "--packed", str(n), *ms, "--engine", eng, "--hist", "--json", j]
                codes[eng], _ = run(cmd)
                with open(j) as f:
                    out[eng] = json.load(f)
        return codes, out

    prng = np.random.default_rng(7)
    packed_cases = {"paley12": paley1(11), "sylvester64": sylvester(6), "J-2I_36": j_minus_2i(36),
                    "paley108": paley1(107), "rand13": prng.choice([-1, 1], size=(13, 13)),
                    "rand70": prng.choice([-1, 1], size=(70, 70)), "one": np.array([[-1]])}
    for name, H in packed_cases.items():
        n = len(H)
        save_packed(p(name + ".packed"), H)
        save_npy(p(name + "_d.npy"), H)
        codes, out = run_packed(p(name + ".packed"), n, [0, 4, 128, 256])
        agree(name + "/packed", codes, out)
        dcodes, dout = run_all(p(name + "_d.npy"), [0, 4, 128, 256])
        check(strip(out["cpp"]) == strip(dout["cpp"]), f"{name}: packed report differs from .npy report")
        check(codes["cpp"] == dcodes["cpp"], f"{name}: packed exit code differs from .npy")
    # exact matrix passes, single sign flip fails
    H = sylvester(6)
    save_packed(p("syl.packed"), H)
    c, _ = run([CPP, p("syl.packed"), "--packed", "64", "-m", "0"])
    check(c == 0, "packed exact Sylvester 64 should pass -m 0")
    H[5, 9] *= -1
    save_packed(p("flip.packed"), H)
    codes, out = run_packed(p("flip.packed"), 64, [0])
    agree("flip/packed", codes, out)
    check(codes["cpp"] == 1 and out["cpp"]["rows"]["moduli"]["0"]["failing_pairs"] == 63, "packed flip not caught")
    # malformed encodings: short, long, nonzero padding, wrong declared order
    H = paley1(11)  # n = 12: 2 bytes per row, 4 padding bits
    raw = np.packbits(H < 0, axis=1, bitorder="little")
    raw.tofile(p("ok12.packed"))
    raw.tobytes()[:-1]
    with open(p("short.packed"), "wb") as fh:
        fh.write(raw.tobytes()[:-1])
    with open(p("long.packed"), "wb") as fh:
        fh.write(raw.tobytes() + b"\x00")
    padded = raw.copy()
    padded[3, 1] |= 0x80
    padded.tofile(p("pad.packed"))
    for name, n in [("short.packed", 12), ("long.packed", 12), ("pad.packed", 12), ("ok12.packed", 11),
                    ("ok12.packed", 13)]:
        c, _ = run([CPP, p(name), "--packed", str(n), "-m", "4"])
        check(c == 2, f"{name} as order {n}: C++ exit {c}, expected 2")
        for eng in ("numpy", "bigint"):
            c, _ = run([sys.executable, PY, p(name), "--packed", str(n), "-m", "4", "--engine", eng])
            check(c == 2, f"{name} as order {n}: python/{eng} exit {c}, expected 2")
    c, _ = run([CPP, p("ok12.packed"), "--packed", "0"])
    check(c == 2, "--packed 0 should exit 2")
    # orientation: a matrix whose rows pass mod 4 but whose columns do not
    orng = random.Random(3)
    found = None
    for _ in range(200000):
        n = orng.choice([4, 6, 8])
        H = np.array([[orng.choice([1, -1]) for _ in range(n)] for _ in range(n)])
        if naive_pass(H, 4) and not naive_pass(H.T, 4):
            found = H
            break
    check(found is not None, "no rows-pass/columns-fail example found")
    if found is not None:
        save_packed(p("orient.packed"), found)
        codes, out = run_packed(p("orient.packed"), len(found), [4])
        agree("orient/packed", codes, out)
        r = out["cpp"]
        check(r["rows"]["moduli"]["4"]["pass"] and not r["columns"]["moduli"]["4"]["pass"] and codes["cpp"] == 1,
              "orientation example: rows should pass, columns fail, overall FAIL")
        c, _ = run([CPP, p("orient.packed"), "--packed", str(len(found)), "-m", "4", "--rows-only"])
        check(c == 0, "orientation example with --rows-only should pass")
    print("  ok")

    if big:
        print("[7] order-2876 mod-128 witness: passes 128, fails 256 on 882088 pairs")
        if not os.path.exists(WITNESS):
            check(False, f"missing {WITNESS}")
        else:
            A = np.load(WITNESS, allow_pickle=False)["H"]
            f = p("w2876.npy")
            save_npy(f, A)
            codes, out = run_all(f, [0, 64, 128, 256])
            agree("w2876", codes, out)
            save_packed(p("w2876.packed"), A)
            pcodes, pout = run_packed(p("w2876.packed"), 2876, [0, 64, 128, 256])
            agree("w2876/packed", pcodes, pout)
            check(strip(pout["cpp"]) == strip(out["cpp"]), "w2876: packed report differs from .npy")
            r = out["cpp"]
            check(r["rows"]["gcd"] == 128 and r["columns"]["gcd"] == 128, "w2876: gcd should be 128")
            check(r["rows"]["moduli"]["128"]["pass"] and r["columns"]["moduli"]["128"]["pass"], "w2876: mod 128")
            check(r["rows"]["moduli"]["256"]["failing_pairs"] == 882088, "w2876: mod-256 failing row pairs")
            print("  ok")

    print()
    if failures:
        print(f"{len(failures)} FAILURE(S)")
        return 1
    print("ALL TESTS PASSED")
    return 0


if __name__ == "__main__":
    sys.exit(main())
