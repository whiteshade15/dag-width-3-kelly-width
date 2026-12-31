#!/bin/sh
# one command: ./check.sh   (about one minute; g++ and python3 only)
set -e
g++ -O2 -w -o widths widths.cpp
echo "== the 12-vertex digraph"; python3 c3.py | ./widths
echo "== all digraphs on at most 5 vertices"; for n in 2 3 4 5; do ./widths all $n; done
echo "== the proof of Theorem 1 executed on random digraphs"
for a in "5 1" "6 2" "7 3" "8 4"; do python3 build_order.py $a 30 & done; wait
