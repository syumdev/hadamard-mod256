#!/usr/bin/env python3
"""mhcheck.py: verify that a +-1 matrix H satisfies H H^T == n I (mod M) for arbitrary moduli M.

Usage: mhcheck.py FILE [-m M]... [--rows-only] [--engine numpy|bigint|both] [--key NAME]
                  [--max-report K] [--hist] [--json OUT]

  M >= 1 checks the congruence mod M; M = 0 checks the exact identity H H^T = n I.
  The gcd of all off-diagonal inner products is always reported. It decides every modulus
  at once: H passes mod M iff M divides the gcd (gcd 0 means H is an exact Hadamard matrix).

Engines (independent implementations; "both" runs both and requires identical results):
  numpy   float64 BLAS matrix product in row blocks. Exact, because every partial sum is an
          integer of absolute value <= n < 2**53. The result is still checked to be integral.
  bigint  standard library only. Rows become Python ints used as bitsets, and the inner
          product is n - 2*popcount(x ^ y).

Input formats: .npy (allow_pickle=False; read without numpy for the bigint engine), .npz
(--key selects the array; default is the only array), and text (one row per line, either
'+'/'-' strings or integers separated by whitespace/commas; '#' starts a comment).

Exit status: 0 = every requested check passes, 1 = a congruence fails, 2 = malformed input.
Checks use explicit if statements, never assert, so `python -O` does not change behaviour.
"""
from __future__ import annotations

import argparse
import ast
import json
import math
import os
import struct
import sys
import tempfile
import zipfile
from collections import Counter

try:
    import numpy as np
except ImportError:  # the bigint engine and the text/.npy readers work without numpy
    np = None


class Malformed(Exception):
    pass


# ---------------------------------------------------------------- input

def _parse_npy_bytes(b: bytes) -> list[list[int]]:
    """Standard-library .npy reader (integer dtypes only; never unpickles)."""
    if b[:6] != b"\x93NUMPY":
        raise Malformed("not an npy file")
    major = b[6]
    if major == 1:
        hlen, off = struct.unpack("<H", b[8:10])[0], 10
    elif major in (2, 3):
        hlen, off = struct.unpack("<I", b[8:12])[0], 12
    else:
        raise Malformed(f"unsupported npy version {major}")
    header = ast.literal_eval(b[off:off + hlen].decode("latin1"))
    descr, fortran, shape = header["descr"], header["fortran_order"], header["shape"]
    if not isinstance(descr, str) or len(shape) != 2:
        raise Malformed("npy array must be 2-dimensional with a simple dtype")
    kind, width = descr[1], int(descr[2:])
    if not ((kind == "i" and width in (1, 2, 4, 8)) or (kind == "u" and width == 1)):
        raise Malformed(f"unsupported dtype {descr} (need integer i1/i2/i4/i8/u1)")
    endian = ">" if descr[0] == ">" else "<"
    code = {1: "b", 2: "h", 4: "i", 8: "q"}[width]
    if kind == "u":
        code = "B"
    rows, cols = shape
    data = b[off + hlen:]
    if len(data) != rows * cols * width:
        raise Malformed("npy data size mismatch")
    flat = struct.unpack(f"{endian}{rows * cols}{code}", data)
    if fortran:
        return [[flat[j * rows + i] for j in range(cols)] for i in range(rows)]
    return [list(flat[i * cols:(i + 1) * cols]) for i in range(rows)]


def _parse_text(s: str) -> list[list[int]]:
    out = []
    for lineno, line in enumerate(s.splitlines(), 1):
        line = line.split("#", 1)[0].replace(",", " ").strip()
        if not line:
            continue
        if " " not in line and "\t" not in line and set(line) <= {"+", "-"}:
            out.append([1 if c == "+" else -1 for c in line])
            continue
        row = []
        for t in line.split():
            if t in ("+", "-"):
                row.append(1 if t == "+" else -1)
                continue
            try:
                row.append(int(t))
            except ValueError:
                raise Malformed(f"line {lineno}: bad token {t!r}") from None
        out.append(row)
    return out


def load(path: str, key: str | None) -> list[list[int]]:
    with open(path, "rb") as f:
        b = f.read()
    if b[:6] == b"\x93NUMPY":
        return _parse_npy_bytes(b)
    if b[:4] == b"PK\x03\x04":  # .npz is a zip of .npy members
        with zipfile.ZipFile(path) as z:
            names = [n for n in z.namelist() if n.endswith(".npy")]
            if key is None:
                if len(names) != 1:
                    raise Malformed(f"npz holds {len(names)} arrays {[n[:-4] for n in names]}; pass --key")
                name = names[0]
            else:
                name = key + ".npy"
                if name not in names:
                    raise Malformed(f"npz has no array {key!r}; available: {[n[:-4] for n in names]}")
            return _parse_npy_bytes(z.read(name))
    try:
        return _parse_text(b.decode("utf-8"))
    except UnicodeDecodeError:
        raise Malformed("unrecognised binary format (need .npy, .npz or text)") from None


def validate(H: list[list[int]]) -> int:
    n = len(H)
    if n == 0:
        raise Malformed("empty matrix")
    for i, row in enumerate(H):
        if len(row) != n:
            raise Malformed(f"not square: row {i} has {len(row)} entries, expected {n}")
        for j, v in enumerate(row):
            if v != 1 and v != -1:
                raise Malformed(f"entry ({i},{j}) = {v} is not +1 or -1")
    return n


# ---------------------------------------------------------------- engines

def _new_side(moduli):
    return {"pairs": 0, "gcd": 0, "hist": Counter(),
            "mods": {M: {"fails": 0, "first": []} for M in moduli}}


def _record(side, i, j, ip, moduli, maxrep):
    for M in moduli:
        ok = ip == 0 if M == 0 else ip % M == 0
        if not ok:
            m = side["mods"][M]
            m["fails"] += 1
            if len(m["first"]) < maxrep:
                m["first"].append([i, j, ip])


class DenseSource:
    """An in-memory matrix that validate() has already checked."""

    def __init__(self, H):
        self.H = H
        self.n = len(H)

    def int_rows(self):
        return [sum(1 << k for k, v in enumerate(r) if v == -1) for r in self.H]

    def block(self, lo, hi):
        return np.asarray(self.H[lo:hi], dtype=np.int8)

    def transpose(self, workdir):
        return DenseSource([list(c) for c in zip(*self.H)])


class PackedSource:
    """Raw packed rows (--packed N): n rows of ceil(n/8) bytes, bit j%8 (LSB first) of byte j/8 of
    row i is 1 iff H[i][j] == -1. Entries are +-1 by construction; the file size and the zero
    padding bits are checked here."""

    def __init__(self, path, n):
        self.path, self.n, self.nb = path, n, (n + 7) // 8
        size = os.path.getsize(path)
        if size != n * self.nb:
            raise Malformed(f"packed file has {size} bytes, expected {n * self.nb} for order {n}")
        if np is not None:
            self.mm = np.memmap(path, mode="r", dtype=np.uint8, shape=(n, self.nb))
            if n % 8 and np.any(self.mm[:, -1] >> (n % 8)):
                bad_row = int(np.flatnonzero(self.mm[:, -1] >> (n % 8))[0])
                raise Malformed(f"nonzero padding bits in packed row {bad_row}")
        else:
            self.mm = None
            with open(path, "rb") as f:
                for i in range(n):
                    row = f.read(self.nb)
                    if n % 8 and row[-1] >> (n % 8):
                        raise Malformed(f"nonzero padding bits in packed row {i}")

    def int_rows(self):
        with open(self.path, "rb") as f:
            return [int.from_bytes(f.read(self.nb), "little") for _ in range(self.n)]

    def block(self, lo, hi):
        bits = np.unpackbits(self.mm[lo:hi], axis=1, count=self.n, bitorder="little")
        return (1 - 2 * bits.astype(np.int8)).astype(np.int8)

    def transpose(self, workdir):
        """Write the bit-transpose of the actual rows to a temporary packed file."""
        out = os.path.join(workdir, "transpose.packed")
        n, nb = self.n, self.nb
        if np is None:
            rows = self.int_rows()
            with open(out, "wb") as f:
                for j in range(n):
                    v = sum(((r >> j) & 1) << i for i, r in enumerate(rows))
                    f.write(v.to_bytes(nb, "little"))
            return PackedSource(out, n)
        dst = np.memmap(out, mode="w+", dtype=np.uint8, shape=(n, nb))
        step = 2048  # columns per block, a multiple of 8
        for c0 in range(0, n, step):
            c1 = min(n, c0 + step)
            bits = np.unpackbits(self.mm[:, c0 // 8:(c1 + 7) // 8], axis=1, bitorder="little")[:, :c1 - c0]
            dst[c0:c1] = np.packbits(np.ascontiguousarray(bits.T), axis=1, bitorder="little")[:, :nb]
        dst.flush()
        del dst
        return PackedSource(out, n)


def side_bigint(src, moduli, maxrep):
    n = src.n
    rows = src.int_rows()
    s = _new_side(moduli)
    for i in range(n):
        a = rows[i]
        for j in range(i + 1, n):
            ip = n - 2 * (a ^ rows[j]).bit_count()
            s["pairs"] += 1
            s["hist"][ip] += 1
            s["gcd"] = math.gcd(s["gcd"], ip)
            if moduli:
                _record(s, i, j, ip, moduli, maxrep)
    return s


def side_numpy(src, moduli, maxrep, block=2048):
    """Row blocks are multiplied as floating-point matrices with BLAS. This is exact: entries are
    +-1, so every partial sum is an integer of absolute value <= n, and n < 2**24 (float32) or
    n < 2**53 (float64). Integrality of each product is re-checked anyway."""
    if np is None:
        raise RuntimeError("numpy engine requested but numpy is not installed")
    n = src.n
    ft = np.float32 if n < 2 ** 24 else np.float64
    s = _new_side(moduli)
    hist = np.zeros(n + 1, dtype=np.int64)
    cand = {M: [] for M in moduli}
    starts = list(range(0, n, block))
    for bi, lo in enumerate(starts):
        hi = min(n, lo + block)
        XI = src.block(lo, hi).astype(ft)
        for lo2 in starts[bi:]:
            hi2 = min(n, lo2 + block)
            XJ = XI if lo2 == lo else src.block(lo2, hi2).astype(ft)
            G = XI @ XJ.T
            Gi = np.rint(G)
            if not np.array_equal(G, Gi):
                raise RuntimeError("non-integral floating-point Gram entry; exactness violated")
            Gi = Gi.astype(np.int64)
            if lo2 == lo:
                ii, jj = np.triu_indices(hi - lo, k=1)
                vals = Gi[ii, jj]
            else:
                ii = jj = None
                vals = Gi.ravel()
            if vals.size == 0:
                continue
            s["pairs"] += int(vals.size)
            hist += np.bincount((vals + n) // 2, minlength=n + 1)
            s["gcd"] = math.gcd(s["gcd"], int(np.gcd.reduce(np.abs(vals))))
            for M in moduli:
                bad = vals != 0 if M == 0 else vals % M != 0
                nb = int(np.count_nonzero(bad))
                if not nb:
                    continue
                s["mods"][M]["fails"] += nb
                idx = np.flatnonzero(bad)[:maxrep]  # row-major order within the tile
                if ii is not None:
                    pairs = [(int(ii[k]) + lo, int(jj[k]) + lo2, int(vals[k])) for k in idx]
                else:
                    w = hi2 - lo2
                    pairs = [(int(k // w) + lo, int(k % w) + lo2, int(vals[k])) for k in idx]
                cand[M].extend(pairs)
    for v in np.flatnonzero(hist):
        s["hist"][int(2 * v - n)] = int(hist[v])
    for M in moduli:  # each tile contributed its lexicographically first failures
        s["mods"][M]["first"] = [list(p) for p in sorted(cand[M])[:maxrep]]
    return s


# ---------------------------------------------------------------- reporting

def side_json(s, hist):
    g = s["gcd"]
    out = {"pairs": s["pairs"], "gcd": g, "v2_gcd": None if g == 0 else (g & -g).bit_length() - 1,
           "moduli": {str(M): {"pass": m["fails"] == 0, "failing_pairs": m["fails"], "first_failures": m["first"]}
                      for M, m in s["mods"].items()}}
    if hist:
        out["histogram"] = {str(k): v for k, v in sorted(s["hist"].items())}
    return out


def run_engine(name, src, moduli, maxrep, rows_only, workdir):
    f = side_numpy if name == "numpy" else side_bigint
    res = {"rows": f(src, moduli, maxrep)}
    if not rows_only:
        res["columns"] = f(src.transpose(os.path.join(workdir, name)), moduli, maxrep)
    return res


def main(argv=None) -> int:
    ap = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    ap.add_argument("file")
    ap.add_argument("-m", "--modulus", type=int, action="append", default=[],
                    help="modulus to check (repeatable); 0 = exact Hadamard identity")
    ap.add_argument("--rows-only", action="store_true", help="check H H^T only (skip H^T H)")
    ap.add_argument("--engine", choices=["numpy", "bigint", "both"], default=None,
                    help="default: numpy if installed, else bigint")
    ap.add_argument("--key", help="array name inside an .npz")
    ap.add_argument("--packed", type=int, metavar="N",
                    help="FILE holds raw packed rows of an order-N matrix (LSB-first, 1 = -1)")
    ap.add_argument("--max-report", type=int, default=5)
    ap.add_argument("--hist", action="store_true", help="include the inner-product histogram in JSON")
    ap.add_argument("--json", help="write a JSON report here")
    a = ap.parse_args(argv)
    moduli = list(dict.fromkeys(a.modulus))
    for M in moduli:
        if M < 0:
            print(f"MALFORMED: modulus must be >= 0, got {M}", file=sys.stderr)
            return 2
    engine = a.engine or ("numpy" if np is not None else "bigint")
    try:
        if a.packed is not None:
            if a.packed < 1:
                raise Malformed("--packed order must be >= 1")
            src = PackedSource(a.file, a.packed)
        else:
            src = DenseSource(load(a.file, a.key))
            validate(src.H)
        n = src.n
    except (Malformed, OSError, ValueError, KeyError, SyntaxError) as e:
        print(f"MALFORMED: {e}", file=sys.stderr)
        if a.json:
            with open(a.json, "w") as f:
                json.dump({"engine": "mhcheck.py", "file": a.file, "malformed": True, "error": str(e)}, f)
        return 2

    engines = ["numpy", "bigint"] if engine == "both" else [engine]
    with tempfile.TemporaryDirectory() as workdir:
        for e in engines:
            os.makedirs(os.path.join(workdir, e))
        results = {e: run_engine(e, src, moduli, a.max_report, a.rows_only, workdir) for e in engines}
    sides = ["rows"] + ([] if a.rows_only else ["columns"])
    if engine == "both":
        r0, r1 = results["numpy"], results["bigint"]
        for sd in sides:
            j0, j1 = side_json(r0[sd], True), side_json(r1[sd], True)
            if j0 != j1:
                print(f"ENGINE DISAGREEMENT on {sd}: numpy={j0} bigint={j1}", file=sys.stderr)
                return 2
    res = results[engines[0]]

    all_pass = all(res[sd]["mods"][M]["fails"] == 0 for sd in sides for M in moduli)
    print(f"file: {a.file}\norder n = {n} (entries all +-1)  engine: {engine}")
    for sd, label in (("rows", "rows    H H^T"), ("columns", "columns H^T H")):
        if sd not in res:
            continue
        s = res[sd]
        g = s["gcd"]
        tail = ("  => EXACT (all inner products vanish)" if g == 0 else
                f"  => passes exactly the moduli dividing {g} (largest power of 2: {g & -g})")
        print(f"{label}: {s['pairs']} pairs, gcd of off-diagonal inner products = {g}{tail}")
        for M in moduli:
            m = s["mods"][M]
            line = f"  mod {'exact' if M == 0 else M}: {'FAIL' if m['fails'] else 'PASS'}"
            if m["fails"]:
                line += f" ({m['fails']} failing pairs; first: " + " ".join(f"({i},{j})={v}" for i, j, v in m["first"]) + ")"
            print(line)
    if moduli:
        print(f"VERDICT: {'PASS' if all_pass else 'FAIL'}")
    if a.json:
        out = {"engine": f"mhcheck.py/{engine}", "file": a.file, "n": n, "moduli": moduli}
        for sd in sides:
            out[sd] = side_json(res[sd], a.hist)
        out["pass"] = all_pass
        with open(a.json, "w") as f:
            json.dump(out, f)
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
