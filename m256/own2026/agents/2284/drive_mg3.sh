#!/bin/bash
# runs mg3.py over the top screened pairs (reach_9_15.json), sequentially
export OMP_NUM_THREADS=1 OPENBLAS_NUM_THREADS=1
python3 -c "
import json; r=json.load(open('reach_9_15.json'))
for x in r[:24]: print(x[1],x[2][1],x[3],x[4][1])" | while read m1 g1 m2 g2; do
  timeout 1500 python3 mg3.py $m1 $g1 $m2 $g2 400
  ls mg3_hit_*.json 2>/dev/null && break
done
