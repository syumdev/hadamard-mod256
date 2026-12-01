#!/bin/bash
cd "$(dirname "$0")"
until mkdir ../.big.lock 2>/dev/null; do sleep 20; done; echo $$ > ../.big.lock/pid
./wag571 z571_h19.bin ${1:-1} ${2:-6600} > logs/wag571.out 2> logs/wag571.err
rm -rf ../.big.lock
