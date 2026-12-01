"""Dispatcher for classical orders > 10000 that are not Paley orders: Cooper-Wallis (cw.py) or Paley
blocks x T-matrices (pm.py). Options are tried in a fixed order; the first whose ingredients exist and
check is used. Only mhcheck's verdict on the written matrix counts."""
import json
from pathlib import Path

import cw
import pm

HERE = Path(__file__).resolve().parent
# explicit choices for orders whose ingredients come from Kumar's repo (verified here before use)
SPECIAL = {10492: ("pm", 43, 61), 12220: ("cw", 65, 47, "kumar"), 13516: ("cw", 109, 31, "sage"),
           14996: ("cw", 163, 23, "sage"), 17876: ("pm", 109, 41), 30956: ("pm", 109, 71),
           36844: ("pm", 151, 61)}


def options(n):
    out = []
    if n in SPECIAL:
        out.append(SPECIAL[n])
    cwo = json.loads((HERE / "large_options.json").read_text()).get(str(n), [None, []])[1]
    rank = {"turyn": 0, "sage": 1, "one": 2}
    out += [("cw", t, w, src) for t, w, src in sorted(cwo, key=lambda o: (rank[o[2]], o[0]))]
    pmo = json.loads((HERE / "pm_options.json").read_text()).get(str(n), [])
    out += [("pm", t, s) for t, s in pmo]
    return out


def build(n, out):
    errs = []
    for o in options(n):
        try:
            if o[0] == "cw":
                return cw.build(n, out, (o[1], o[2], o[3]))
            return pm.build(n, out, (o[1], o[2]))
        except (ValueError, FileNotFoundError) as e:
            errs.append(f"{o}: {e}")
    raise ValueError(f"no construction succeeded for {n}: {errs}")
