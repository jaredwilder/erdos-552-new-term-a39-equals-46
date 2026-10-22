"""cadical model (stdout with v-lines) -> edge list for N. usage: decode.py N model.txt out.edges"""
import sys, itertools
N = int(sys.argv[1]); vals = set()
for line in open(sys.argv[2]):
    if line.startswith("v"): vals |= {int(x) for x in line.split()[1:] if int(x) > 0}
with open(sys.argv[3], "w") as f:
    for idx, (i, j) in enumerate(itertools.combinations(range(N), 2), 1):
        if idx in vals: f.write("%d %d\n" % (i, j))
