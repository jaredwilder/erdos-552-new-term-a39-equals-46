"""Independent cover check: every admissible neighbourhood of f=44 (degree 7, <=1 neighbour per block, block choice in the
enc552e-allowed set, optional 45) satisfies at least one cube in box_receipts/cubes/list.txt."""
import itertools
N = 46; idx = {p: i for i, p in enumerate(itertools.combinations(range(N), 2), 1)}
E = lambda a, b: idx[(min(a, b), max(a, b))]
sizes = [5]*6 + [6]; blocks, pos = [], 8
for s in sizes: blocks.append(list(range(pos, pos + s))); pos += s
cubes = [set(map(int, l.split()[1:])) for l in open("box_receipts/cubes/list.txt")]
allowed = [[b[0], b[-1]] if len(b) == 5 else [b[0]] for b in blocks]
tot = cov = 0
for adj45 in (0, 1):
    for pick in itertools.product(*[[None] + a for a in allowed]):
        nb = [x for x in pick if x is not None] + ([45] if adj45 else [])
        if len(nb) != 7: continue
        tot += 1
        asg = {E(44, y) if y in nb else -E(44, y) for y in range(N) if y != 44}
        cov += any(c <= asg for c in cubes)
print("admissible neighbourhoods", tot, "covered", cov, "cubes", len(cubes))
