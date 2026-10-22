import Mathlib

/-! Erdos #552, upper bound step (1): the counting lemma.
A C4-free graph on 46 vertices with minimum degree >= 7 is 7-regular, and for EVERY vertex v the
neighbourhood N(v) spans m(v) edges with m(v) in {2,3}; each vertex of N(v) has at most one
neighbour inside N(v), so those m(v) edges form a matching. -/

open Finset

namespace R552Count

variable (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj]

/-- C4-free: two distinct vertices have at most one common neighbour. -/
def C4free : Prop := ∀ a c : Fin 46, a ≠ c → (univ.filter (fun x => G.Adj a x ∧ G.Adj c x)).card ≤ 1

def deg (i : Fin 46) : ℕ := (univ.filter (G.Adj i)).card

/-- number of edges spanned by N(v) -/
def edgesIn (v : Fin 46) : ℕ :=
  (univ.filter (fun p : Fin 46 × Fin 46 => p.1 < p.2 ∧ G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2)).card

variable {G}

lemma inner_le_one (hC : C4free G) (v i : Fin 46) (hi : G.Adj v i) :
    (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card ≤ 1 :=
  hC i v (G.ne_of_adj hi).symm

lemma split_deg (v i : Fin 46) :
    deg G i ≤ 1 + (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card
      + (univ.filter (fun x => G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x))).card := by
  unfold deg
  calc (univ.filter (G.Adj i)).card
      ≤ (({v} : Finset (Fin 46)) ∪ univ.filter (fun x => G.Adj i x ∧ G.Adj v x)
          ∪ univ.filter (fun x => G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x))).card := by
        apply card_le_card
        intro x hx
        simp only [mem_filter, mem_univ, true_and] at hx
        simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and]
        by_cases h1 : x = v
        · exact Or.inl (Or.inl h1)
        · by_cases h2 : G.Adj v x
          · exact Or.inl (Or.inr ⟨hx, h2⟩)
          · exact Or.inr ⟨hx, h1, h2⟩
    _ ≤ _ := by
        refine (card_union_le _ _).trans ?_
        have := card_union_le ({v} : Finset (Fin 46)) (univ.filter (fun x => G.Adj i x ∧ G.Adj v x))
        simp only [card_singleton] at this
        omega

lemma cross_le (hC : C4free G) (v : Fin 46) :
    ∑ i ∈ univ.filter (G.Adj v), (univ.filter (fun x => G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x))).card
      ≤ (univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)).card := by
  have h1 : ∀ i, (univ.filter (fun x => G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x))).card
      = ∑ u ∈ univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x), if G.Adj i u then 1 else 0 := by
    intro i
    rw [card_filter, ← sum_filter_add_sum_filter_not univ (fun x => x ≠ v ∧ ¬ G.Adj v x)]
    have : ∑ x ∈ univ.filter (fun x => ¬ (x ≠ v ∧ ¬ G.Adj v x)),
        (if G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x) then 1 else 0) = 0 := by
      apply sum_eq_zero; intro x hx; simp only [mem_filter] at hx; simp [hx.2]
    rw [this, add_zero]
    apply sum_congr rfl; intro x hx; simp only [mem_filter] at hx; simp [hx.2]
  simp_rw [h1]
  rw [sum_comm, card_eq_sum_ones]
  apply sum_le_sum
  intro u hu
  simp only [mem_filter, mem_univ, true_and] at hu
  rw [← card_filter]
  have := hC u v hu.1
  refine le_trans (card_le_card ?_) this
  intro x hx
  simp only [mem_filter, mem_univ, true_and] at hx ⊢
  exact ⟨G.symm hx.2, hx.1⟩

lemma outside_card (v : Fin 46) :
    (univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)).card + deg G v + 1 = 46 := by
  unfold deg
  have e1 := filter_card_add_filter_neg_card_eq_card (s := (univ : Finset (Fin 46))) (fun x => x = v)
  have e2 := filter_card_add_filter_neg_card_eq_card
    (s := univ.filter (fun x : Fin 46 => ¬ x = v)) (fun x => G.Adj v x)
  simp only [filter_filter, card_univ, Fintype.card_fin] at e1 e2
  have hv : (univ.filter (fun x : Fin 46 => x = v)).card = 1 := by
    rw [filter_eq' univ v]; simp
  have hS : univ.filter (fun x => ¬ x = v ∧ G.Adj v x) = univ.filter (G.Adj v) := by
    ext x; simp only [mem_filter, mem_univ, true_and]
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨fun hx => G.ne_of_adj h hx.symm, h⟩
  rw [hS] at e2
  have hO : univ.filter (fun x => ¬ x = v ∧ ¬ G.Adj v x)
      = univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x) := rfl
  rw [hO] at e2
  omega

lemma inner_sum (v : Fin 46) :
    ∑ i ∈ univ.filter (G.Adj v), (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card
      = 2 * edgesIn G v := by
  let P := univ.filter (fun p : Fin 46 × Fin 46 => G.Adj v p.1 ∧ G.Adj v p.2 ∧ G.Adj p.1 p.2)
  have hP : ∑ i ∈ univ.filter (G.Adj v), (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card
      = P.card := by
    rw [card_filter, ← univ_product_univ, sum_product]
    rw [← sum_filter_add_sum_filter_not univ (G.Adj v)]
    have : ∑ x ∈ univ.filter (fun x => ¬ G.Adj v x), ∑ y : Fin 46,
        (if G.Adj v (x, y).1 ∧ G.Adj v (x, y).2 ∧ G.Adj (x, y).1 (x, y).2 then 1 else 0) = 0 := by
      apply sum_eq_zero; intro x hx; simp only [mem_filter] at hx
      apply sum_eq_zero; intro y _; simp [hx.2]
    rw [this, add_zero]
    apply sum_congr rfl; intro x hx; simp only [mem_filter, mem_univ, true_and] at hx
    rw [card_filter]; apply sum_congr rfl; intro y _
    by_cases h1 : G.Adj x y <;> by_cases h2 : G.Adj v y <;> simp [h1, h2, hx]
  rw [hP]
  have hsplit : P = P.filter (fun p => p.1 < p.2) ∪ P.filter (fun p => ¬ p.1 < p.2) :=
    (filter_union_filter_neg_eq _ _).symm
  rw [hsplit, card_union_of_disjoint (disjoint_filter_filter_neg _ _ _)]
  have hlt : (P.filter (fun p => p.1 < p.2)).card = edgesIn G v := by
    unfold edgesIn; congr 1; ext p
    simp only [P, mem_filter, mem_univ, true_and]; tauto
  have hgt : (P.filter (fun p => ¬ p.1 < p.2)).card = (P.filter (fun p => p.1 < p.2)).card := by
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨⟨hp.1.2.1, hp.1.1, G.symm hp.1.2.2⟩, ?_⟩
      have hne : p.1 ≠ p.2 := G.ne_of_adj hp.1.2.2
      omega
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro b hb
      refine ⟨(b.2, b.1), ?_, rfl⟩
      simp only [P, mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨⟨hb.1.2.1, hb.1.1, G.symm hb.1.2.2⟩, by omega⟩
  omega

theorem at_max (hC : C4free G) (hmin : ∀ u, 7 ≤ deg G u) (v : Fin 46)
    (_hmax : ∀ u, deg G u ≤ deg G v) :
    deg G v = 7 ∧ 2 ≤ edgesIn G v ∧ edgesIn G v ≤ 3 := by
  have hsplit : ∀ i ∈ univ.filter (G.Adj v), 6 ≤ (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card
      + (univ.filter (fun x => G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x))).card := by
    intro i _; have := split_deg (G := G) v i; have := hmin i; omega
  have hsum := sum_le_sum hsplit
  rw [sum_const, smul_eq_mul, sum_add_distrib, inner_sum] at hsum
  have hcross := cross_le hC v
  have hout := outside_card (G := G) v
  have hinner : ∑ i ∈ univ.filter (G.Adj v), (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card
      ≤ ∑ i ∈ univ.filter (G.Adj v), 1 := sum_le_sum (fun i hi => by
        simp only [mem_filter, mem_univ, true_and] at hi; exact inner_le_one hC v i hi)
  rw [inner_sum, ← card_eq_sum_ones] at hinner
  have hd : (univ.filter (G.Adj v)).card = deg G v := rfl
  rw [hd] at hsum hinner
  have := hmin v
  omega

/-- THE COUNTING LEMMA: C4-free, 46 vertices, min degree >= 7  =>  7-regular and every
neighbourhood spans exactly 2 or 3 edges. -/
theorem counting_lemma (hC : C4free G) (hmin : ∀ u, 7 ≤ deg G u) :
    (∀ u, deg G u = 7) ∧ (∀ u, edgesIn G u = 2 ∨ edgesIn G u = 3) := by
  obtain ⟨v, -, hv⟩ := exists_max_image univ (deg G) univ_nonempty
  have hv' : ∀ u, deg G u ≤ deg G v := fun u => hv u (mem_univ u)
  have h7 := (at_max hC hmin v hv').1
  have hreg : ∀ u, deg G u = 7 := fun u => le_antisymm (h7 ▸ hv' u) (hmin u)
  refine ⟨hreg, fun u => ?_⟩
  have := at_max hC hmin u (fun w => by rw [hreg w, hreg u])
  omega

/-- each vertex of N(v) has at most one neighbour inside N(v): the spanned edges form a matching -/
theorem matching (hC : C4free G) (v i : Fin 46) (hi : G.Adj v i) :
    (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card ≤ 1 := inner_le_one hC v i hi

end R552Count

#print axioms R552Count.counting_lemma
#print axioms R552Count.matching
