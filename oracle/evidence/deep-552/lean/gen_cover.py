"""Generate R552Cover.lean from box_receipts/cubes/list.txt: the 320 cubes decoded to (neighbour of 44, sign),
and a kernel-decided cover check mirroring check_cover.py.  usage: python gen_cover.py list.txt out.lean"""
import itertools, sys
N = 46
pairs = list(itertools.combinations(range(N), 2))
cubes = []
for line in open(sys.argv[1]):
    xs = list(map(int, line.split()))[1:]
    c = []
    for l in xs:
        a, b = pairs[abs(l) - 1]
        assert 44 in (a, b), (a, b)
        y = b if a == 44 else a
        c.append("(%d, %s)" % (y, "true" if l > 0 else "false"))
    cubes.append("[" + ", ".join(c) + "]")
src = """/-! Erdos #552 step 4: the 320 cubes (box_receipts/cubes/list.txt, decoded: each literal = (y, sign) for the
edge variable {44, y}) cover every admissible neighbourhood of vertex 44, exactly as check_cover.py: blocks
B1..B7 = [8..12],[13..17],[18..22],[23..27],[28..32],[33..37],[38..43]; per block 44 picks nothing or an allowed
vertex (b0 or b4 for size-5 blocks, b0 for the size-6 block); optionally 45; total degree 7.
Kernel-decided (decide +kernel), core Lean only. -/
namespace R552Cover

def blocks : List (List Nat) := [[8,9,10,11,12],[13,14,15,16,17],[18,19,20,21,22],[23,24,25,26,27],
  [28,29,30,31,32],[33,34,35,36,37],[38,39,40,41,42,43]]
def allowed : List (List Nat) := blocks.map fun b => if b.length == 5 then [b.head!, b.getLast!] else [b.head!]

def picks : List (List (Option Nat)) → List (List Nat)
  | [] => [[]]
  | o :: os => (picks os).flatMap fun rest => o.map fun x => match x with | none => rest | some y => y :: rest

def admissible : List (List Nat) :=
  ([false, true].flatMap fun a45 =>
    (picks (allowed.map fun l => none :: l.map some)).map fun nb => if a45 then 45 :: nb else nb).filter
    fun nb => nb.length == 7

def cubes : List (List (Nat × Bool)) := [
""" + ",\n".join("  " + c for c in cubes) + """]

def sat (nb : List Nat) (c : List (Nat × Bool)) : Bool := c.all fun (y, s) => nb.contains y == s

theorem count_admissible : admissible.length = 320 := by decide +kernel
theorem count_cubes : cubes.length = 320 := by decide +kernel
theorem cover : admissible.all (fun nb => cubes.any (sat nb)) = true := by decide +kernel

end R552Cover

#print axioms R552Cover.count_admissible
#print axioms R552Cover.cover
"""
open(sys.argv[2], "w", encoding="utf-8").write(src)
print("cubes", len(cubes))
