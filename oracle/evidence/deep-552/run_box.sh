#!/bin/bash
# usage: run_box.sh N n D   -> /root/deep552/runs/N_n_D.{cnf,enc.txt,log,drat}
cd /root/deep552 && mkdir -p runs && t=runs/$1_$2_$3
python3 enc552.py $1 $2 $3 $t.cnf > $t.enc.txt || { echo "encoder exit $?" >> $t.enc.txt; exit 0; }
s=$(date +%s)
nice -n 10 cadical -q --binary=true $t.cnf $t.drat > $t.log 2>&1
echo "rc=$? wall_s=$(( $(date +%s)-s ))" >> $t.log
