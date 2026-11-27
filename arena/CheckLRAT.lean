import Std.Tactic.BVDecide.LRAT.Checker
import Std.Tactic.BVDecide.LRAT.Parser

/-! Strict reader for the archived encoder's one-clause-per-line DIMACS dialect.
Execution uses Lean's verified LRAT checker, not a kernel reduction of the concrete certificate.
No trust in the producer is needed for checking the supplied CNF's inconsistency, but parsing
and execution still need to be bound to the theorem for an end-to-end kernel proof. -/
open Std.Sat Std.Tactic.BVDecide

def tokens (s : String) : List String := (s.splitOn " ").filter (· != "")

def readCNF (path : System.FilePath) : IO (CNF Nat) := do
  let h ← IO.FS.Handle.mk path .read
  let hdr := tokens (← h.getLine).trimAscii.toString
  let ["p", "cnf", v, c] := hdr | throw (IO.userError "bad DIMACS header")
  let some nv := v.toNat? | throw (IO.userError "bad variable count")
  let some nc := c.toNat? | throw (IO.userError "bad clause count")
  let mut clauses := Array.emptyWithCapacity nc
  for _ in [:nc] do
    let line ← h.getLine
    if line.isEmpty then throw (IO.userError "truncated CNF")
    let ts := tokens line.trimAscii.toString
    let "0" :: rest := ts.reverse | throw (IO.userError "missing terminator")
    let mut clause : CNF.Clause Nat := []
    for t in rest do
      let some n := t.toInt? | throw (IO.userError "bad literal")
      if n == 0 || n.natAbs > nv then throw (IO.userError "literal out of range")
      clause := (n.natAbs - 1, n > 0) :: clause
    clauses := clauses.push clause
  if !(← h.getLine).isEmpty then throw (IO.userError "trailing data")
  return ⟨clauses⟩

def main (args : List String) : IO UInt32 := do
  let [cnfPath, proofPath] := args | throw (IO.userError "usage: CheckLRAT.lean CNF LRAT")
  let cnf ← readCNF cnfPath
  IO.println s!"clauses={cnf.clauses.size}"
  let proof ← LRAT.loadLRATProof proofPath
  IO.println s!"actions={proof.size}"
  if LRAT.check proof cnf then
    IO.println "VERIFIED LRAT UNSAT"
    return 0
  IO.println "REJECTED"
  return 1
