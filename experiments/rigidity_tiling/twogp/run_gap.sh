#!/bin/bash
# usage: run_gap.sh s  -> odd M from 2^s-1 to 5(2^(s-2)-1), results in gap_s<s>/
s=$1; lo=$(( (1<<s) - 1 )); hi=$(( 5*((1<<(s-2))-1) ))
mkdir -p gap_s$s
seq $lo 2 $hi | xargs -P 5 -I{} sh -c "nice -n 5 ./twogp $s {} > gap_s$s/M{}.txt"
grep -h "checked" gap_s$s/M*.txt | sort -t= -k3 -n > gap_s$s/summary.txt
