# Canonical Ramsey lower bound

The archived October 14 witness gives the unconditional theorem
`R552Lower.ramsey_lower_unconditional : 46 ≤ SimpleGraph.graphRamsey (SimpleGraph.cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 39))`.

Source: `oracle/evidence/deep-552/lean/R552Lower.lean`, with the original 45-vertex masks unchanged. The new adapter proves absence of the two canonical graph copies, transfers the witness to every smaller size, and supplies an elementary finite existence bound at 80, so the infimum is nonempty.

Replay in Formal Conjectures at commit `9097e2f90e66d2f6244209cb1c07f7120d17ec53` (Lean 4.33.1), after its Mathlib cache/setup:

```sh
lake env lean /absolute/path/to/arena/R552ArenaLower.lean
```

The audit records only standard Lean axioms. The result is a lower bound, not a proof of equality at 46. The archived upper-bound SAT encoding still requires a formal bridge. No exact finite target is present in the arena catalogue, so this is a standalone contribution in the original repository, not a claim of solving the arena's general Erdős 552 question.
