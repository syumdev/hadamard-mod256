# paper/

- `main.tex`: the manuscript (amsart).
- `main.pdf`: the compiled manuscript.

Build with `tectonic main.tex` or `latexmk -pdf main.tex`. The packages used are amsart, amsmath,
amssymb, amsthm, booktabs, array, geometry and hyperref.

The paper proves the reduction (the ledger theorem, composition, inflation and the construction
families) in the text. The finite certificates it relies on are in this repository: their Lean
proofs are in `../lean`, and the matrices can be rebuilt and checked with `../verifier`. See the
top-level `README.md`.
