"""Cube-and-conquer over runs/e_46_39_7_3_6.cnf. Cubes = neighbourhood of f=44 across blocks of N(0) (covering, see
enc552e): case A: f hits all 7 blocks, not ~45; case B: f ~ 45 and misses exactly one block. Per hit matched block:
b0 or b4; unmatched block B7: b0. 64 + 256 = 320 cubes. Each cube: base CNF + unit clauses, cadical with DRAT.
usage: python3 cubes_e.py WORKERS TIMEOUT_S"""
import itertools, subprocess, sys, os, time
from concurrent.futures import ThreadPoolExecutor
N, D, f, g = 46, 7, 44, 45
sizes = [5, 5, 5, 5, 5, 5, 6]
blocks, pos = [], D + 1
for s in sizes: blocks.append(list(range(pos, pos + s))); pos += s
idx = {p: i for i, p in enumerate(itertools.combinations(range(N), 2), 1)}
E = lambda a, b: idx[(min(a, b), max(a, b))]
cubes = []
for miss in [None] + list(range(7)):
    hit = [i for i in range(7) if i != miss]
    choices = [[blocks[i][0], blocks[i][-1]] if i < 6 else [blocks[i][0]] for i in hit]
    for pick in itertools.product(*choices):
        lits = [E(f, g) if miss is not None else -E(f, g)]
        for i, x in zip(hit, pick):
            lits += [E(f, x)] + [-E(f, y) for y in blocks[i] if y != x]
        if miss is not None: lits += [-E(f, y) for y in blocks[miss]]
        cubes.append(lits)
print(len(cubes), "cubes", flush=True)
base = open("runs/e_46_39_7_3_6.cnf").read().split("\n", 1)
nv, nc = map(int, base[0].split()[2:4])
os.makedirs("cubes", exist_ok=True)
W, T = int(sys.argv[1]), int(sys.argv[2])
def run(c):
    i, lits = c
    p = "cubes/c%03d" % i
    if os.path.exists(p + ".log") and "rc=" in open(p + ".log").read(): return
    with open(p + ".cnf", "w") as fh:
        fh.write("p cnf %d %d\n" % (nv, nc + len(lits))); fh.write(base[1])
        for l in lits: fh.write("%d 0\n" % l)
    t = time.time()
    r = subprocess.run(["nice", "-n", "10", "cadical", "-q", "--binary=true", "-t", str(T), p + ".cnf", p + ".drat"], capture_output=True, text=True)
    with open(p + ".log", "w") as fh: fh.write(r.stdout[-2000:] + "\nrc=%d wall_s=%d\n" % (r.returncode, time.time() - t))
    if r.returncode == 20:
        os.remove(p + ".cnf")   # regenerable from base + cube (cube literals in cubes/list.txt)
    print(i, r.returncode, int(time.time() - t), flush=True)
with open("cubes/list.txt", "w") as fh:
    for i, l in enumerate(cubes): fh.write("%d %s\n" % (i, " ".join(map(str, l))))
with ThreadPoolExecutor(W) as ex: list(ex.map(run, enumerate(cubes)))
print("done", flush=True)
