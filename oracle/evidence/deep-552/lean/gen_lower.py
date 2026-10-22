"""Generate R552Lower.lean from witness_n39_N45.edges (bitmask adjacency, kernel-decided checks + bridge proofs)."""
import sys
N = 45
m = [0]*N
for line in open(sys.argv[1]):
    a, b = map(int, line.split()); m[a] |= 1 << b; m[b] |= 1 << a
src = open(sys.argv[2]).read().replace("@MASKS@", ", ".join(map(str, m)))
open(sys.argv[3], "w").write(src)
