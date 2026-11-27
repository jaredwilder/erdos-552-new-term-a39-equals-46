import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega
import Std.Sat.CNF.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Tauto

/-! The sequential cardinality-counter clauses in the archived enc552e.py.
Indices are zero based, x i means that literal i is true, and s i j is the
auxiliary variable at row i, column j. A satisfying original assignment extends
by prefixCount counts. This proves the direction needed to transfer UNSAT back to
an original graph; it does not yet verify DIMACS serialization or relabelling. -/
namespace R552Sinz

def prefixCount (x : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => prefixCount x i + (if x i then 1 else 0)

lemma prefix_mono (x : ℕ → Bool) : Monotone (prefixCount x) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [prefixCount]
  omega

/-- All six clause families of the nontrivial Sinz counter, including the
last overflow clause. The two trivial branches of the Python encoder are
handled separately below. -/
def Clauses (x : ℕ → Bool) (s : ℕ → ℕ → Prop) (m r : ℕ) : Prop :=
  (x 0 = true → s 0 0) ∧
  (∀ j, 1 ≤ j → j < r → ¬ s 0 j) ∧
  (∀ i, 1 ≤ i → i < m-1 → (x i = true → s i 0) ∧ (s (i-1) 0 → s i 0)) ∧
  (∀ i j, 1 ≤ i → i < m-1 → 1 ≤ j → j < r →
    (x i = true → s (i-1) (j-1) → s i j) ∧ (s (i-1) j → s i j)) ∧
  (∀ i, 1 ≤ i → i < m → x i = true → ¬ s (i-1) (r-1))

theorem extension (x : ℕ → Bool) (m r : ℕ) (hr : 0 < r) (hm : r < m)
    (h : prefixCount x m ≤ r) : ∃ s : ℕ → ℕ → Prop, Clauses x s m r := by
  refine ⟨fun i j => j+1 ≤ prefixCount x (i+1), ?_⟩
  unfold Clauses
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hx
    simp [prefixCount, hx]
  · intro j hj _
    simp only [prefixCount, Nat.zero_add]
    split <;> omega
  · intro i hi _
    have he : i-1+1 = i := by omega
    dsimp only
    rw [he, prefixCount]
    constructor
    · intro hx
      simp [hx]
    · intro hs
      omega
  · intro i j hi _ hj _
    have he : i-1+1 = i := by omega
    dsimp only
    rw [he, prefixCount]
    constructor
    · intro hx hs
      simp [hx]
      omega
    · intro hs
      omega
  · intro i hi him hx hs
    have he : i-1+1 = i := by omega
    rw [he] at hs
    have hle := prefix_mono x (show i+1 ≤ m by omega)
    rw [prefixCount, if_pos hx] at hle
    omega

lemma prefix_le_length (x : ℕ → Bool) (m : ℕ) : prefixCount x m ≤ m := by
  induction m with
  | zero => simp [prefixCount]
  | succ i ih => rw [prefixCount]; split <;> omega

theorem zero_branch (x : ℕ → Bool) (m : ℕ) (h : prefixCount x m ≤ 0) :
    ∀ i < m, x i = false := by
  intro i hi
  cases hx : x i with
  | false => rfl
  | true =>
    have hle := prefix_mono x (show i+1 ≤ m by omega)
    rw [prefixCount, if_pos hx] at hle
    omega

/-- For every bound used by the Python encoder, a satisfying input has
an extension to the corresponding clause families. -/
theorem encoder_extension (x : ℕ → Bool) (m r : ℕ) (h : prefixCount x m ≤ r) :
    (r ≥ m) ∨ (r = 0 ∧ ∀ i < m, x i = false) ∨
    (0 < r ∧ r < m ∧ ∃ s : ℕ → ℕ → Prop, Clauses x s m r) := by
  by_cases hm : r ≥ m
  · exact Or.inl hm
  right
  by_cases hr : r = 0
  · exact Or.inl ⟨hr, zero_branch x m (hr ▸ h)⟩
  right
  exact ⟨by omega, by omega, extension x m r (by omega) (by omega) h⟩
/-- The counter is forced to contain every attained prefix threshold. -/
theorem forced (x : ℕ → Bool) (s : ℕ → ℕ → Prop) (m r : ℕ)
    (h : Clauses x s m r) : ∀ i < m-1, ∀ j < r,
      j+1 ≤ prefixCount x (i+1) → s i j := by
  rcases h with ⟨h0, _, hrow, hstep, _⟩
  intro i
  induction i with
  | zero =>
    intro _ j hj hcnt
    simp only [prefixCount, Nat.zero_add] at hcnt
    cases hx : x 0 <;> simp [hx] at hcnt
    have hj0 : j = 0 := by omega
    subst j
    exact h0 hx
  | succ i ih =>
    intro hi j hj hc
    have hi' : i < m-1 := by omega
    rw [prefixCount] at hc
    have hrow' := hrow (i+1) (by omega) hi
    have he : i+1-1 = i := by omega
    rw [he] at hrow'
    cases j with
    | zero =>
      cases hx : x (i+1)
      · exact hrow'.2 (ih hi' 0 hj (by simp [hx] at hc; omega))
      · exact hrow'.1 hx
    | succ j =>
      have hh := hstep (i+1) (j+1) (by omega) hi (by omega) hj
      rw [he, show j+1-1 = j by omega] at hh
      cases hx : x (i+1)
      · exact hh.2 (ih hi' (j+1) hj (by simp [hx] at hc; omega))
      · exact hh.1 hx (ih hi' j (by omega) (by simp [hx] at hc; omega))

/-- Conversely a satisfying counter assignment enforces the cardinality bound. -/
theorem soundness (x : ℕ → Bool) (s : ℕ → ℕ → Prop) (m r : ℕ)
    (hr : 0 < r) (h : Clauses x s m r) : prefixCount x m ≤ r := by
  have hall : ∀ i ≤ m, prefixCount x i ≤ r := by
    intro i
    induction i with
    | zero => simp [prefixCount]
    | succ i ih =>
      intro hi
      have hb := ih (by omega)
      rw [prefixCount]
      cases hx : x i
      · simp [hx, hb]
      · simp only [hx, if_true]
        by_cases he : prefixCount x i + 1 ≤ r
        · exact he
        exfalso
        have hri : r ≤ prefixCount x i := by omega
        have hip : 1 ≤ i := by
          by_cases hn : 1 ≤ i
          · exact hn
          have hz : i = 0 := by omega
          subst i
          simp [prefixCount] at hri
          omega
        have hidx : i-1+1 = i := by omega
        have hs := forced x s m r h (i-1) (by omega) (r-1) (by omega) (by rw [hidx]; omega)
        exact h.2.2.2.2 i hip (by omega) hx hs
  exact hall m le_rfl

theorem counter_iff (x : ℕ → Bool) (m r : ℕ) (hr : 0 < r) (hm : r < m) :
    (∃ s, Clauses x s m r) ↔ prefixCount x m ≤ r := by
  constructor
  · rintro ⟨s,hs⟩
    exact soundness x s m r hr hs
  · exact extension x m r hr hm
end R552Sinz
#print axioms R552Sinz.encoder_extension
#print axioms R552Sinz.counter_iff

namespace R552Sinz
open Std.Sat
inductive Var where
  | input (i : ℕ)
  | aux (i j : ℕ)
  deriving DecidableEq
open Var

def lit (i : ℕ) (b : Bool) : Literal Var := (input i,b)
def auxLit (i j : ℕ) (b : Bool) : Literal Var := (aux i j,b)

/-- A typed, executable representation of precisely the nontrivial clause families
in `atmost` (ordered as in the archived Python loop). -/
def counterClauses (m r : ℕ) : List (CNF.Clause Var) :=
  [[lit 0 false, auxLit 0 0 true]] ++
  ((List.range (r-1)).map fun j => [auxLit 0 (j+1) false]) ++
  ((List.range (m-2)).flatMap fun t =>
    let i := t+1
    [[lit i false, auxLit i 0 true], [auxLit t 0 false, auxLit i 0 true]] ++
    ((List.range (r-1)).flatMap fun u =>
      let j := u+1
      [[lit i false, auxLit t u false, auxLit i j true],
       [auxLit t j false, auxLit i j true]]) ++
    [[lit i false, auxLit t (r-1) false]]) ++
  [[lit (m-1) false, auxLit (m-2) (r-1) false]]

def counterCNF (m r : ℕ) : CNF Var := ⟨(counterClauses m r).toArray⟩

def assignment (x : ℕ → Bool) : Var → Bool
  | input i => x i
  | aux i j => decide (j+1 ≤ prefixCount x (i+1))

lemma counter_clause_eval (x : ℕ → Bool) (m r : ℕ) (hr : 0 < r) (hm : r < m)
    (h : prefixCount x m ≤ r) :
    ∀ c ∈ counterClauses m r, CNF.Clause.eval (assignment x) c = true := by
  intro c hc
  simp only [counterClauses, List.mem_append, List.mem_cons, List.not_mem_nil, or_false,
    List.mem_map, List.mem_range, List.mem_flatMap] at hc
  rcases hc with ((hfirst | ⟨j,hj,hrj⟩) | ⟨t,ht,hinner⟩) | hlast
  · subst c
    cases hx : x 0 <;> simp [lit, auxLit, assignment, CNF.Clause.eval, prefixCount, hx]
  · subst c
    cases hx : x 0 <;> simp [auxLit, assignment, CNF.Clause.eval, prefixCount, hx] <;> omega
  · have he : prefixCount x (t+1+1) = prefixCount x (t+1) + (if x (t+1) then 1 else 0) := rfl
    have hle := prefix_mono x (show t+1+1 ≤ m by omega)
    rcases hinner with ((hrow | hrow) | ⟨u,hu,hstep | hstep⟩) | hover
    · subst c
      cases hx : x (t+1) <;> simp [lit, auxLit, assignment, CNF.Clause.eval, he, hx]
    · subst c
      cases hx : x (t+1) <;> simp [auxLit, assignment, CNF.Clause.eval, he, hx] <;> omega
    · subst c
      cases hx : x (t+1) <;> simp [lit, auxLit, assignment, CNF.Clause.eval, he, hx] <;> omega
    · subst c
      cases hx : x (t+1) <;> simp [auxLit, assignment, CNF.Clause.eval, he, hx] <;> omega
    · subst c
      rw [he] at hle
      cases hx : x (t+1) <;> simp [lit, auxLit, assignment, CNF.Clause.eval, hx] at hle ⊢ <;> omega
  · subst c
    simp [lit, auxLit, assignment, CNF.Clause.eval]
    have hi : m-2+1 = m-1 := by omega
    have he : m-1+1 = m := by omega
    rw [hi]
    have hh := h
    rw [← he, prefixCount] at hh
    cases hx : x (m-1) <;> simp [hx] at hh ⊢ <;> omega

theorem counterCNF_sat (x : ℕ → Bool) (m r : ℕ) (hr : 0 < r) (hm : r < m)
    (h : prefixCount x m ≤ r) : (counterCNF m r).Sat (assignment x) := by
  simp only [CNF.Sat, CNF.eval, counterCNF, Array.all_eq_true_iff_forall_mem]
  intro c hc
  exact counter_clause_eval x m r hr hm h c (by simpa using hc)
end R552Sinz
#print axioms R552Sinz.counterCNF_sat
