import sys, json, numpy as np
from pathlib import Path
sys.path.insert(0, str(Path(__file__).resolve().parent.parent.parent / "classical"))
from gs_extract import dense_from_png
n = int(sys.argv[1]); t = 3; w = n // 12
H = dense_from_png(n).astype(np.int64)
cls, pos = [], []
for b in range(12):
    B = H[0:w, b*w:(b+1)*w]
    for k, C in enumerate(cls):
        if np.array_equal(B, C) or np.array_equal(B, -C): pos[k].append(b); break
    else: cls.append(B); pos.append([b])
print("positions", pos)
ops = {"T": lambda X: X.T, "Rc": lambda X: X[:, ::-1], "Rr": lambda X: X[::-1, :], "RcT": lambda X: X.T[:, ::-1],
       "neg-shiftc": lambda X: np.roll(X[:, ::-1], 1, axis=1), "neg-shiftr": lambda X: np.roll(X[::-1, :], 1, axis=0)}
for a in range(len(cls)):
    for b in range(len(cls)):
        for name, f in ops.items():
            Y = f(cls[a])
            if np.array_equal(Y, cls[b]) or np.array_equal(Y, -cls[b]):
                print(f"class{b} = ±{name}(class{a})")
for k, C in enumerate(cls):
    print(k, "sym", np.array_equal(C, C.T), "rowsums", sorted(set(C.sum(1).tolist()))[:5], "circ?", all(np.array_equal(np.roll(C[0], i), C[i]) for i in range(w)))
G = sum(C @ C.T for C in cls)
print("sum all classes C C^T diag", set(np.diag(G).tolist()) , "offdiag max", np.abs(G - np.diag(np.diag(G))).max())
