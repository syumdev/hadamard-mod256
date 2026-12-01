#!/bin/bash
cd "$(dirname "$0")"
while pgrep -f "check_one.sh 30956" > /dev/null; do sleep 10; done
for n in "$@"; do ./check_one.sh $n $n > reports/run_$n.out 2>&1; done
