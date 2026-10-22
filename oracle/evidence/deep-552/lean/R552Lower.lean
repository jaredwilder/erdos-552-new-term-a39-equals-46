import Mathlib

/-! Erdos #552 lower bound: R(C4, K_{1,39}) > 45.
An explicit graph on 45 vertices (adjacency bitmasks from witness_n39_N45.edges) is C4-free and
has minimum degree 6 (so every vertex has at most 38 non-neighbours: the complement has no K_{1,39}).
All finite checks run in the kernel (`decide +kernel`), no native_decide. -/

namespace R552Lower

def masks : List Nat := [558350075968, 1134441857088, 8815430860872, 68854751300, 2340757733472, 4673260240976, 63, 17871495299072, 4467320160768, 2233659826432, 8934640336896, 34634616274945, 567221977088, 687261942280, 585323775008, 622778650640, 826815291522, 264241153, 1170382798880, 18257871120, 2474442232840, 17729897627780, 4063233, 1375463440900, 4537767301376, 8865081132034, 17609902923808, 38671630472, 8625590816, 1112464687362, 17600784909312, 2207630295044, 8805354078352, 8321499137, 8830520397828, 2216337359362, 17592219894024, 1099530511376, 4398056013984, 129025, 137984477186, 17628694317584, 9070987708704, 4419554905092, 2268885682304]
def mask (i : Nat) : Nat := masks.getD i 0
def adjB (i j : Nat) : Bool := (mask i).testBit j

def symOK : Bool := (List.range 45).all fun i => (List.range 45).all fun j => adjB i j == adjB j i
def loopOK : Bool := (List.range 45).all fun i => !adjB i i
/-- any two distinct vertices have at most one common neighbour: AND of masks is 0 or a power of two -/
def c4OK : Bool := (List.range 45).all fun a => (List.range 45).all fun c =>
  a == c || (mask a &&& mask c == 0 || (List.range 45).any fun i => mask a &&& mask c == 2 ^ i)
def degOK : Bool := (List.range 45).all fun v => decide (6 ≤ ((List.range 45).filter fun u => adjB v u).length)

theorem symOK_t : symOK = true := by decide +kernel
theorem loopOK_t : loopOK = true := by decide +kernel
theorem c4OK_t : c4OK = true := by decide +kernel
theorem degOK_t : degOK = true := by decide +kernel

theorem adj_symm (i j : Fin 45) (h : adjB i j = true) : adjB j i = true := by
  have := symOK_t; simp only [symOK, List.all_eq_true, List.mem_range, beq_iff_eq] at this
  rw [← this i i.2 j j.2]; exact h

def G : SimpleGraph (Fin 45) where
  Adj i j := adjB i j = true
  symm := fun i j h => adj_symm i j h
  loopless := ⟨fun i h => by
    have := loopOK_t; simp only [loopOK, List.all_eq_true, List.mem_range, Bool.not_eq_true'] at this
    rw [this i i.2] at h; exact Bool.false_ne_true h⟩

instance : DecidableRel G.Adj := fun i j => inferInstanceAs (Decidable (adjB i j = true))

/-- C4-free: no two distinct vertices a ≠ c have two distinct common neighbours b ≠ d. -/
theorem c4_free (a b c d : Fin 45) (hac : a ≠ c) (hbd : b ≠ d)
    (h1 : G.Adj a b) (h2 : G.Adj b c) (h3 : G.Adj c d) (h4 : G.Adj d a) : False := by
  have hc := c4OK_t
  simp only [c4OK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
    List.any_eq_true] at hc
  have key := hc a a.2 c c.2
  have hab : adjB a b = true := h1
  have hcb : adjB c b = true := adj_symm _ _ h2
  have hcd : adjB c d = true := h3
  have had : adjB a d = true := adj_symm _ _ h4
  have xb : (mask a &&& mask c).testBit b = true := by
    rw [Nat.testBit_and]; simp [adjB] at hab hcb; simp [hab, hcb]
  have xd : (mask a &&& mask c).testBit d = true := by
    rw [Nat.testBit_and]; simp [adjB] at had hcd; simp [had, hcd]
  refine Or.elim key (fun h => hac (Fin.ext h)) (fun k => Or.elim k (fun h => ?_) (fun hex => ?_))
  · rw [h] at xb; simp at xb
  · obtain ⟨i, _, h⟩ := hex
    rw [h, Nat.testBit_two_pow] at xb xd
    simp at xb xd
    exact hbd (Fin.ext (xb.symm.trans xd))

/-- Minimum degree 6 (kernel evaluates the Finset filter over Fin 45 directly). -/
theorem min_degree : ∀ v : Fin 45, 6 ≤ (Finset.univ.filter (G.Adj v)).card := by decide +kernel

/-- Lower bound packaged: C4-free and every vertex has at most 38 non-neighbours (no K_{1,39} in the complement). -/
theorem lower_bound_45 :
    (∀ a b c d : Fin 45, a ≠ c → b ≠ d → G.Adj a b → G.Adj b c → G.Adj c d → G.Adj d a → False) ∧
    (∀ v : Fin 45, (Finset.univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u)).card ≤ 38) := by
  refine ⟨fun a b c d h1 h2 h3 h4 h5 h6 => c4_free a b c d h1 h2 h3 h4 h5 h6, ?_⟩
  decide +kernel

end R552Lower

#print axioms R552Lower.c4_free
#print axioms R552Lower.min_degree
#print axioms R552Lower.lower_bound_45
