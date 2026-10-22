#!/bin/bash
# usage: run_box_b.sh N n D m  -> /root/deep552/runs/b_N_n_D_m.{cnf,enc.txt,log,drat}
cd /root/deep552 && mkdir -p runs && t=runs/b_$1_$2_$3_$4
python3 enc552b.py $1 $2 $3 $4 $t.cnf > $t.enc.txt || { echo "encoder exit $?" >> $t.enc.txt; exit 0; }
s=$(date +%s)
nice -n 10 cadical -q --binary=true $t.cnf $t.drat > $t.log 2>&1
echo "rc=$? wall_s=$(( $(date +%s)-s ))" >> $t.log
