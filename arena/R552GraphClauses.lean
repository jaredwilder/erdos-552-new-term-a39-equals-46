import Std.Sat.CNF.Basic
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Tauto
import Mathlib.Data.Nat.Basic
import Lean.Elab.Tactic.Omega

/-! Semantic soundness of the non-counter clause families used by enc552b/e.
Typed variables are intentionally separate from DIMACS numbering. The next
binding step must prove that the concrete encoder assigns the same variables
and enumerates exactly these clause families. -/
namespace R552GraphClauses
open Std.Sat

inductive Var where
  | edge (a b : Nat)
  | tri (a b c : Nat)
  | inTri (a b : Nat)
  deriving DecidableEq
open Var

def E (a b : Nat) : Var := edge (min a b) (max a b)
def T (a b c : Nat) : Var := tri (min a (min b c)) (max (min a b) (min (max a b) c)) (max a (max b c))
def I (a b : Nat) : Var := inTri (min a b) (max a b)
def lit (v : Var) (p : Bool) : Literal Var := (v,p)

def c4Clause (a b c d : Nat) : CNF.Clause Var :=
  [lit (E a c) false,lit (E c b) false,lit (E a d) false,lit (E d b) false]
def triangleClauses (a b c : Nat) : List (CNF.Clause Var) :=
  [[lit (T a b c) false,lit (E a b) true],
   [lit (T a b c) false,lit (E b c) true],
   [lit (T a b c) false,lit (E a c) true],
   [lit (T a b c) true,lit (E a b) false,lit (E b c) false,lit (E a c) false]]

def triFlagClauses (a b : Nat) (ws : List Nat) : List (CNF.Clause Var) :=
  (lit (I a b) false :: ws.map (fun w => lit (T a b w) true)) ::
    ws.map (fun w => [lit (T a b w) false,lit (I a b) true])

theorem c4_sat (A : Var → Bool) (a b c d : Nat)
    (h : ¬ (A (E a c) = true ∧ A (E c b) = true ∧ A (E a d) = true ∧ A (E d b) = true)) :
    CNF.Clause.eval A (c4Clause a b c d) = true := by
  simp [c4Clause, lit, CNF.Clause.eval]
  cases h1 : A (E a c) <;> cases h2 : A (E c b) <;>
    cases h3 : A (E a d) <;> cases h4 : A (E d b) <;> simp_all

theorem triangle_sat (A : Var → Bool) (a b c : Nat)
    (h : A (T a b c) = (A (E a b) && A (E b c) && A (E a c))) :
    ∀ C ∈ triangleClauses a b c, CNF.Clause.eval A C = true := by
  intro C hC
  simp only [triangleClauses, List.mem_cons, List.not_mem_nil, or_false] at hC
  rcases hC with hC|hC|hC|hC <;> subst C <;>
    simp [lit, CNF.Clause.eval, h] <;>
    cases h1 : A (E a b) <;> cases h2 : A (E b c) <;> cases h3 : A (E a c) <;> simp_all

lemma any_tri (A : Var → Bool) (a b : Nat) (ws : List Nat) :
    CNF.Clause.eval A (ws.map fun w => lit (T a b w) true) =
    ws.any (fun w => A (T a b w)) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    simp only [List.map_cons, CNF.Clause.eval_cons, ih, List.any_cons]
    simp [lit]

theorem triFlag_sat (A : Var → Bool) (a b : Nat) (ws : List Nat)
    (h : A (I a b) = ws.any (fun w => A (T a b w))) :
    ∀ C ∈ triFlagClauses a b ws, CNF.Clause.eval A C = true := by
  intro C hC
  simp only [triFlagClauses, List.mem_cons, List.mem_map] at hC
  rcases hC with he | ⟨w,hw,he⟩
  · subst C
    rw [CNF.Clause.eval_cons, any_tri, ← h]
    cases hh : A (I a b) <;> simp [lit, hh]
  · subst C
    simp [lit, CNF.Clause.eval]
    cases hh : A (T a b w) with
    | false => simp [hh]
    | true =>
      right
      rw [h, List.any_eq_true]
      exact ⟨w,hw,hh⟩

theorem unit_sat (A : Var → Bool) (v : Var) (b : Bool) (h : A v = b) :
    CNF.Clause.eval A [lit v b] = true := by simp [lit, CNF.Clause.eval, h]
end R552GraphClauses
#print axioms R552GraphClauses.c4_sat
#print axioms R552GraphClauses.triangle_sat
#print axioms R552GraphClauses.triFlag_sat
#print axioms R552GraphClauses.unit_sat

namespace R552GraphClauses
open Std.Sat Var

def triangle (adj : Nat → Nat → Bool) (a b c : Nat) : Bool :=
  adj a b && adj b c && adj a c

def others (n a b : Nat) : List Nat := (List.range n).filter (fun w => w != a && w != b)

def graphAssignment (n : Nat) (adj : Nat → Nat → Bool) : Var → Bool
  | edge a b => adj a b
  | tri a b c => triangle adj a b c
  | inTri a b => (others n a b).any (triangle adj a b)

lemma edge_value (n : Nat) (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) (a b : Nat) :
    graphAssignment n adj (E a b) = adj a b := by
  by_cases hab : a ≤ b
  · simp [E,graphAssignment,Nat.min_eq_left hab,Nat.max_eq_right hab]
  · have hba : b ≤ a := by omega
    simp [E,graphAssignment,Nat.min_eq_right hba,Nat.max_eq_left hba,hs b a]

lemma triangle_swap12 (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) (a b c : Nat) :
    triangle adj b a c = triangle adj a b c := by
  unfold triangle
  rw [hs b a]
  ac_rfl

lemma triangle_swap23 (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) (a b c : Nat) :
    triangle adj a c b = triangle adj a b c := by
  unfold triangle
  rw [hs c b]
  ac_rfl

lemma tri_value (n : Nat) (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) (a b c : Nat) :
    graphAssignment n adj (T a b c) = triangle adj a b c := by
  unfold T graphAssignment
  by_cases hab : a ≤ b
  · by_cases hbc : b ≤ c
    · have hac : a ≤ c := by omega
      simp [Nat.min_eq_left hab,Nat.min_eq_left hbc,Nat.max_eq_right hab,
        Nat.max_eq_right hbc,Nat.min_eq_left hac,Nat.max_eq_right hac]
    · have hcb : c ≤ b := by omega
      by_cases hac : a ≤ c
      · simp [Nat.min_eq_left hab,Nat.min_eq_right hcb,Nat.max_eq_right hab,
          Nat.max_eq_left hcb,Nat.min_eq_left hac,Nat.max_eq_right hac,triangle_swap23 adj hs]
      · have hca : c ≤ a := by omega
        simp [Nat.min_eq_left hab,Nat.min_eq_right hcb,Nat.max_eq_right hab,
          Nat.max_eq_left hcb,Nat.min_eq_right hca,Nat.max_eq_left hca]
        rw [triangle_swap12 adj hs, triangle_swap23 adj hs]
  · have hba : b ≤ a := by omega
    by_cases hac : a ≤ c
    · have hbc : b ≤ c := by omega
      simp [Nat.min_eq_right hba,Nat.min_eq_left hbc,Nat.max_eq_left hba,
        Nat.max_eq_right hac,Nat.min_eq_left hac,Nat.max_eq_right hbc,Nat.max_eq_right hba,triangle_swap12 adj hs]
    · have hca : c ≤ a := by omega
      by_cases hbc : b ≤ c
      · simp [Nat.min_eq_right hba,Nat.min_eq_left hbc,Nat.max_eq_left hba,
          Nat.max_eq_left hca,Nat.min_eq_right hca,Nat.max_eq_right hbc]
        rw [triangle_swap23 adj hs, triangle_swap12 adj hs]
      · have hcb : c ≤ b := by omega
        simp [Nat.min_eq_right hba,Nat.min_eq_right hcb,Nat.max_eq_left hba,
          Nat.max_eq_left hca,Nat.min_eq_right hca,Nat.max_eq_left hcb]
        rw [triangle_swap12 adj hs,triangle_swap23 adj hs,triangle_swap12 adj hs]

lemma others_comm (n a b : Nat) : others n a b = others n b a := by
  unfold others
  congr 1
  funext w
  exact Bool.and_comm _ _

lemma flag_value (n : Nat) (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) (a b : Nat) :
    graphAssignment n adj (I a b) = (others n a b).any (fun w => graphAssignment n adj (T a b w)) := by
  simp only [tri_value n adj hs]
  by_cases hab : a ≤ b
  · simp [I,graphAssignment,Nat.min_eq_left hab,Nat.max_eq_right hab]
  · have hba : b ≤ a := by omega
    simp [I,graphAssignment,Nat.min_eq_right hba,Nat.max_eq_left hba,
      triangle_swap12 adj hs,others_comm n b a]
    congr 1
    funext w
    exact triangle_swap12 adj hs a b w

/-- For any symmetric adjacency predicate all triangle-definition and triangle-flag
clauses are satisfied by its actual triangle incidences. -/
theorem graph_triangle_clauses (n : Nat) (adj : Nat → Nat → Bool) (hs : ∀ a b, adj a b = adj b a) :
    (∀ a b c, ∀ C ∈ triangleClauses a b c, CNF.Clause.eval (graphAssignment n adj) C = true) ∧
    (∀ a b, ∀ C ∈ triFlagClauses a b (others n a b), CNF.Clause.eval (graphAssignment n adj) C = true) := by
  constructor
  · intro a b c
    apply triangle_sat
    simp [tri_value n adj hs,edge_value n adj hs,triangle]
  · intro a b
    exact triFlag_sat _ _ _ _ (flag_value n adj hs a b)
end R552GraphClauses
#print axioms R552GraphClauses.graph_triangle_clauses
