"""Independent checker: edge-list file, N, n. Checks simple graph, C4-free (every pair shares <=1 neighbour),
and complement has no K_{1,n} (every vertex has complement degree N-1-deg <= n-1)."""
import sys, itertools
path, N, n = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
A = [[0]*N for _ in range(N)]; m = 0
for line in open(path):
    a, b = map(int, line.split()); assert a != b and 0 <= a < N and 0 <= b < N and not A[a][b]
    A[a][b] = A[b][a] = 1; m += 1
deg = [sum(r) for r in A]
c4 = max(sum(A[a][x] & A[b][x] for x in range(N)) for a, b in itertools.combinations(range(N), 2))
maxcomp = max(N - 1 - d for d in deg)
print("N=%d edges=%d mindeg=%d max_common_nbrs=%d max_complement_deg=%d (need <= %d)" % (N, m, min(deg), c4, maxcomp, n - 1))
print("VALID" if c4 <= 1 and maxcomp <= n - 1 else "INVALID")
