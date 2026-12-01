# Track L5 scripts (Miyamoto I)

| File | What it does |
|---|---|
| `plan.py` | Parses the math74 `M(...)` recipes of the remaining classical orders (lean `remaining_by_family.json`) into input trees, and checks that q = n/4 is a prime power with q ≡ 1 (mod 4). Writes `plan.json`. |
| `extract_inputs.py` | Decodes the input PNGs (`png/`, or `../classical/png_cache`), checks that each is exactly Hadamard, and extracts GS or bordered words. Accepts the words only if their PAF and sum conditions hold. Writes `input_words.json`, which includes PNG SHA-256s. |
| `decode.py` | PNG to dense matrix, using track C's decoder in `../classical/construct.py`. |
| `gen_lean.py` | Generates `../../lean/Miyamoto/{InputWords,Instances}.lean`. |

The three PNGs downloaded here are 940, 2212 and 2356, fetched from https://www.math74.com/Hadamard/.
