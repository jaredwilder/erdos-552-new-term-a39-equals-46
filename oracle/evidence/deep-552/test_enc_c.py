"""Sanity test for enc552c triangle constraint: small instances; every SAT model decoded and checked
(C4-free, degrees, exactly TRI triangle-edges per vertex). Run on the box (needs cadical)."""
import itertools, subprocess, sys
res = []
for N in range(8, 15):
    for D in (3, 4):
        k = D
        for M in range(0, D // 2 + 1):
            for TRI in range(0, D + 1):
                r = subprocess.run(["python3", "enc552c.py", str(N), str(N - k), str(D), str(M), "/tmp/t.cnf", str(TRI)], capture_output=True, text=True)
                if r.returncode: continue
                o = subprocess.run(["cadical", "-q", "/tmp/t.cnf"], capture_output=True, text=True).stdout
                if "s SATISFIABLE" not in o: res.append((N, D, M, TRI, "UNSAT")); continue
                vals = {int(x) for l in o.splitlines() if l.startswith("v") for x in l.split()[1:] if int(x) > 0}
                A = [[0]*N for _ in range(N)]
                for idx, (i, j) in enumerate(itertools.combinations(range(N), 2), 1):
                    if idx in vals: A[i][j] = A[j][i] = 1
                ok = all(D >= sum(A[v]) >= k for v in range(N))
                ok &= all(sum(A[a][x] & A[b][x] for x in range(N)) <= 1 for a, b in itertools.combinations(range(N), 2))
                ok &= all(sum(1 for u in range(N) if A[v][u] and any(A[v][w] and A[u][w] for w in range(N))) == TRI for v in range(N))
                ok &= sum(A[0]) == D
                res.append((N, D, M, TRI, "SAT ok" if ok else "SAT BAD"))
for x in res: print(*x)
print("BAD count", sum(1 for x in res if x[-1] == "SAT BAD"), "SAT ok", sum(1 for x in res if x[-1] == "SAT ok"))
