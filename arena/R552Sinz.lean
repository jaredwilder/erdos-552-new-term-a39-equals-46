import Mathlib.Order.Monotone.Basic
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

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
