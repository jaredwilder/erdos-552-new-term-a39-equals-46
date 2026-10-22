"""Pure-python DIMACS encoder (no pysat) for Erdos #552 decision instances, derived from oracle/dmsl/ramsey_c4_star.py.
Instance (N, n): exists C4-free graph on N vertices with min degree k = N - n  (<=> R(C4,K_{1,n}) > N).
Symmetry breaking (all sound, by relabelling):
  S1 vertex 0 has MAXIMUM degree D (one instance per D); all degrees in [k, D]; N(0) = {1..D}.
  Counting lemma: a vertex u outside N[0] shares <=1 neighbour with 0, so has <=1 neighbour in N(0);
     a vertex in N(0) has <=1 neighbour inside N(0) (else C4 through 0). Hence each i in N(0) has >= k-2
     neighbours outside N[0], all disjoint: D*(k-2) <= N-1-D, else the D-case is empty (no SAT call needed).
     Finer: sum_i outdeg(i) >= D*(k-1) - 2m <= N-1-D, m = #edges inside N(0)  => m >= ceil((D*(k-1)-(N-1-D))/2).
  S2 edges inside N(0) form a matching on pairs (1,2),(3,4),...; pair t+1 used => pair t used.
  S3 vertex i in N(0) gets the block of k-2 outside vertices D+1+(i-1)(k-2) ... (relabel outside vertices).
usage: python enc552b.py N n D m out.cnf
enc552b = enc552 + case split on m = #matched pairs inside N(0) (exactly m), and EXACT outside blocks:
  matched i in N(0) (i <= 2m) has outdeg >= k-2, unmatched has >= k-1; when sum of these lower bounds equals
  N-1-D (or less), block i is fixed to its lower bound size in order; remaining outside vertices free.
  Valid because outside vertices have <=1 neighbour in N(0) (relabelling outside vertices by block).
  Every vertex v has degree in [k,D]; vertex 0 has max degree D.
enc552c (usage: enc552c.py N n D m out.cnf TRI) adds, for every vertex v, "exactly TRI of v's edges lie in a triangle".
  Justification for (46,39): only D=7 survives counting, so G is 7-regular and every vertex may play vertex 0;
  case m=2 is UNSAT (DRAT-verified, runs/b_46_39_7_2), so every vertex has m(v)=3, i.e. N(v) induces exactly
  3 disjoint edges; then exactly 6 of the 7 edges at v lie in a triangle (C4-free: each edge in <=1 triangle).
enc552d (same usage) adds, valid when TRI = 2*(number of matched pairs) holds for every vertex, i.e. m(v)=3 for all v:
  block B_i of i in N(0) = N(i) minus {0, partner of i}. Since N(i) induces exactly 3 disjoint edges + 1 single,
  B_i induces floor(|B_i|/2)-ish pairs: matched i (|B_i|=5): 0-i? no - pair (0,?) ... see below.
  i matched (i<=6): N(i) = {0, partner, B_i}; 0-partner is NOT an edge pattern we need: 0 and i are adjacent and
  the triangle {0,i,partner} uses pair (0,partner) inside N(i); so B_i (5 vertices) holds the other 2 pairs + 1 single.
  i = 7 unmatched: N(7) = {0} + B_7 (6 vertices); 0 is the single (edge 0-7 is in no triangle), so B_7 holds 3 pairs.
  Block vertices are interchangeable, so WLOG pairs are (b0,b1),(b2,b3)[,(b4,b5)] and no other edges inside the block.
enc552e adds: the first free outside vertex f = N-2 (distance 3 from 0; exists when free_outside=2) has at most one
  neighbour per block (two in B_i would share them with i -> C4). Block-internal automorphisms (swap pairs, swap inside
  a pair) are symmetries of every clause above, so WLOG f's neighbour in B_i is b0 or the single b4 (i matched),
  or b0 (i unmatched, all 3 pairs alike)."""
import itertools, sys
N, n, D, M, out = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4]), sys.argv[5]
TRI = int(sys.argv[6])
k = N - n
pairs0 = D // 2
_mmin = -(-(D*(k-1) - (N-1-D)) // 2)
if _mmin > pairs0: print("EMPTY by counting (m >= %d > %d)" % (_mmin, pairs0)); sys.exit(3)
if D * (k - 2) > N - 1 - D: print("EMPTY by counting: D(k-2)=%d > N-1-D=%d" % (D*(k-2), N-1-D)); sys.exit(3)
if N * k % 2 and D == k: print("EMPTY by parity: k-regular on odd*odd"); sys.exit(3)
nv = 0
def new():
    global nv; nv += 1; return nv
e = {}
for i, j in itertools.combinations(range(N), 2): e[(i, j)] = new()
E = lambda a, b: e[(min(a, b), max(a, b))]
cl = []
for a, b in itertools.combinations(range(N), 2):
    for c, d in itertools.combinations([x for x in range(N) if x not in (a, b)], 2):
        cl.append([-E(a, c), -E(c, b), -E(a, d), -E(d, b)])
def atmost(lits, r):               # Sinz sequential counter: sum(lits) <= r
    m = len(lits)
    if r >= m: return
    if r == 0:
        for l in lits: cl.append([-l])
        return
    s = [[new() for _ in range(r)] for _ in range(m - 1)]
    cl.append([-lits[0], s[0][0]])
    for j in range(1, r): cl.append([-s[0][j]])
    for i in range(1, m - 1):
        cl.append([-lits[i], s[i][0]]); cl.append([-s[i-1][0], s[i][0]])
        for j in range(1, r):
            cl.append([-lits[i], -s[i-1][j-1], s[i][j]]); cl.append([-s[i-1][j], s[i][j]])
        cl.append([-lits[i], -s[i-1][r-1]])
    cl.append([-lits[m-1], -s[m-2][r-1]])
for v in range(N):
    lits = [E(v, u) for u in range(N) if u != v]
    atmost(lits, D)                                   # max degree D
    atmost([-l for l in lits], (N - 1) - k)           # min degree k
for j in range(1, N):                                 # S1
    cl.append([E(0, j)] if j <= D else [-E(0, j)])
pairs = [(2*t+1, 2*t+2) for t in range(D // 2)]       # S2
for i, j in itertools.combinations(range(1, D + 1), 2):
    if (i, j) not in pairs: cl.append([-E(i, j)])
for t in range(1, len(pairs)): cl.append([-E(*pairs[t]), E(*pairs[t-1])])
mmin = -(-(D*(k-1) - (N-1-D)) // 2)
if mmin > len(pairs): print("EMPTY by counting (m >= %d > %d)" % (mmin, len(pairs))); sys.exit(3)
if M < max(mmin, 0) or M > len(pairs): print("EMPTY m=%d outside [%d,%d]" % (M, max(mmin,0), len(pairs))); sys.exit(3)
for t in range(len(pairs)): cl.append([E(*pairs[t])] if t < M else [-E(*pairs[t])])
sizes = [k - 2 if i <= 2 * M else k - 1 for i in range(1, D + 1)]
if sum(sizes) > N - 1 - D: print("EMPTY blocks %d > %d" % (sum(sizes), N - 1 - D)); sys.exit(3)
pos = D + 1
for i in range(1, D + 1):
    for t in range(sizes[i - 1]): cl.append([E(i, pos + t)])
    pos += sizes[i - 1]
tv = {}
for a, b, c in itertools.combinations(range(N), 3):
    x = new(); tv[(a, b, c)] = x
    cl.append([-x, E(a, b)]); cl.append([-x, E(b, c)]); cl.append([-x, E(a, c)])
    cl.append([x, -E(a, b), -E(b, c), -E(a, c)])
it = {}
for u, v in itertools.combinations(range(N), 2):
    y = new(); it[(u, v)] = y
    ts = [tv[tuple(sorted((u, v, w)))] for w in range(N) if w not in (u, v)]
    cl.append([-y] + ts)
    for t in ts: cl.append([-t, y])
for v in range(N):
    lits = [it[(min(u, v), max(u, v))] for u in range(N) if u != v]
    atmost(lits, TRI); atmost([-l for l in lits], len(lits) - TRI)
pos = D + 1
for i in range(1, D + 1):
    blk = list(range(pos, pos + sizes[i - 1])); pos += sizes[i - 1]
    npairs = len(blk) // 2 if (i <= 2 * M) == (len(blk) % 2 == 1) else None
    if i <= 2 * M: npairs = (len(blk) - 1) // 2
    else: npairs = len(blk) // 2
    want = {(blk[2*t], blk[2*t+1]) for t in range(npairs)}
    for a, b in itertools.combinations(blk, 2):
        cl.append([E(a, b)] if (a, b) in want else [-E(a, b)])
if N - 1 - D - sum(sizes) == 2:
    f = N - 2
    pos = D + 1
    for i in range(1, D + 1):
        blk = list(range(pos, pos + sizes[i - 1])); pos += sizes[i - 1]
        allowed = {blk[0], blk[-1]} if len(blk) % 2 == 1 else {blk[0]}
        for x in blk:
            if x not in allowed: cl.append([-E(f, x)])
with open(out, "w") as f:
    f.write("p cnf %d %d\n" % (nv, len(cl)))
    for c in cl: f.write(" ".join(map(str, c)) + " 0\n")
print("m=%d free_outside=%d " % (M, N-1-D-sum(sizes)) + "N=%d n=%d k=%d D=%d vars=%d clauses=%d mmin=%d" % (N, n, k, D, nv, len(cl), mmin))
