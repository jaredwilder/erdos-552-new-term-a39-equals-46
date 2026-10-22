"""Lower-bound search for a(39): C4-free graph on 45 vertices with min degree >= 6 (complement has no K_{1,39}).
Start: Erdos-Renyi polarity graph ER_7 (57 vertices, PG(2,7), loops dropped) ; delete 12 vertices by randomized greedy."""
import itertools, random, sys
q = 7
pts = []
for v in itertools.product(range(q), repeat=3):
    if any(v):
        f = next(x for x in v if x)
        inv = pow(f, q - 2, q)
        w = tuple(x * inv % q for x in v)
        if w not in pts: pts.append(w)
N0 = len(pts); assert N0 == 57
adj = [set() for _ in range(N0)]
for i, j in itertools.combinations(range(N0), 2):
    if sum(a * b for a, b in zip(pts[i], pts[j])) % q == 0:
        adj[i].add(j); adj[j].add(i)
def ok(keep, d):
    return all(len(adj[v] & keep) >= d for v in keep)
random.seed(int(sys.argv[1]) if len(sys.argv) > 1 else 1)
target, d = int(sys.argv[2]), int(sys.argv[3])
for trial in range(20000):
    keep = set(range(N0))
    while len(keep) > target:
        # remove vertex whose removal keeps most slack; random among candidates whose neighbours all have deg > d
        cands = [v for v in keep if all(len(adj[u] & keep) > d for u in adj[v] & keep)]
        if not cands: break
        keep.discard(random.choice(cands))
    if len(keep) == target and ok(keep, d):
        ks = sorted(keep); idx = {v: i for i, v in enumerate(ks)}
        with open("witness_N%d_d%d.edges" % (target, d), "w") as f:
            for i, j in itertools.combinations(ks, 2):
                if j in adj[i]: f.write("%d %d\n" % (idx[i], idx[j]))
        print("FOUND trial", trial); break
else:
    print("none")
