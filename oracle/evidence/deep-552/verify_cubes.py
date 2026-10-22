"""drat-trim every UNSAT cube: rebuild cube CNF = base + units from cubes/list.txt, check cubes/cNNN.drat.
Writes cubes/cNNN.check (last lines of drat-trim). Loops until all cubes have a check. usage: verify_cubes.py WORKERS"""
import os, subprocess, sys, time
from concurrent.futures import ThreadPoolExecutor
base = open("runs/e_46_39_7_3_6.cnf").read().split("\n", 1)
nv, nc = map(int, base[0].split()[2:4])
cubes = {int(l.split()[0]): list(map(int, l.split()[1:])) for l in open("cubes/list.txt")}
def ver(i):
    p = "cubes/c%03d" % i
    if os.path.exists(p + ".check"): return
    lg = open(p + ".log").read()
    if "rc=" not in lg: return
    if "rc=20" not in lg:
        open(p + ".check", "w").write("NOT UNSAT: " + lg[-200:]); return
    tmp = "/tmp/v%03d.cnf" % i
    with open(tmp, "w") as fh:
        fh.write("p cnf %d %d\n" % (nv, nc + len(cubes[i]))); fh.write(base[1])
        for l in cubes[i]: fh.write("%d 0\n" % l)
    r = subprocess.run(["nice", "-n", "10", "./drat-trim-master/drat-trim", tmp, p + ".drat", "-t", "40000"], capture_output=True, text=True)
    os.remove(tmp)
    open(p + ".check", "w").write("\n".join(r.stdout.splitlines()[-4:]) + "\n")
    print(i, "VERIFIED" if "s VERIFIED" in r.stdout else "FAIL", flush=True)
W = int(sys.argv[1])
while True:
    todo = [i for i in cubes if not os.path.exists("cubes/c%03d.check" % i) and os.path.exists("cubes/c%03d.log" % i)]
    if not todo and all(os.path.exists("cubes/c%03d.check" % i) for i in cubes): break
    with ThreadPoolExecutor(W) as ex: list(ex.map(ver, todo))
    time.sleep(20)
ok = sum("s VERIFIED" in open("cubes/c%03d.check" % i).read() for i in cubes)
print("VERIFIED %d / %d" % (ok, len(cubes)), flush=True)
