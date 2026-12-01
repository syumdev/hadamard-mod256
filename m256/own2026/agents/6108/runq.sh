#!/bin/bash
# sequential SAT queue: each line "cnf timeout"
cd "$(dirname "$0")"
while read f to; do
  [ -z "$f" ] && continue
  echo "start $f $(date +%T)" >> queue.log
  timeout $to cadical -q $f > ${f%.cnf}.out
  echo "end $f $(head -1 ${f%.cnf}.out) $(date +%T)" >> queue.log
done < queue.txt
echo ALLDONE >> queue.log
