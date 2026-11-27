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
  exact ⟨G.adj_symm hx.2, hx.1⟩

lemma outside_card (v : Fin 46) :
    (univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)).card + deg G v + 1 = 46 := by
  unfold deg
  have e1 := card_filter_add_card_filter_not (s := (univ : Finset (Fin 46))) (fun x => x = v)
  have e2 := card_filter_add_card_filter_not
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
    (filter_union_filter_not_eq _ _).symm
  rw [hsplit, card_union_of_disjoint (disjoint_filter_filter_not _ _ _)]
  have hlt : (P.filter (fun p => p.1 < p.2)).card = edgesIn G v := by
    unfold edgesIn; congr 1; ext p
    simp only [P, mem_filter, mem_univ, true_and]; tauto
  have hgt : (P.filter (fun p => ¬ p.1 < p.2)).card = (P.filter (fun p => p.1 < p.2)).card := by
    apply card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [P, mem_filter, mem_univ, true_and] at hp ⊢
      refine ⟨⟨hp.1.2.1, hp.1.1, G.adj_symm hp.1.2.2⟩, ?_⟩
      have hne : p.1 ≠ p.2 := G.ne_of_adj hp.1.2.2
      omega
    · intro a _ b _ h; simp only [Prod.mk.injEq] at h; exact Prod.ext h.2 h.1
    · intro b hb
      refine ⟨(b.2, b.1), ?_, rfl⟩
      simp only [P, mem_filter, mem_univ, true_and] at hb ⊢
      exact ⟨⟨hb.1.2.1, hb.1.1, G.adj_symm hb.1.2.2⟩, by omega⟩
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

/-! ===================== R552Blocks: the graph steps after the counting lemma =====================
Setting: G C4-free on Fin 46, 7-regular, and (after the SAT step "m = 2 is UNSAT" - external) every
vertex has m = edgesIn = 3. Fix any vertex v (the encoder's vertex 0). -/

namespace R552Count

variable {G : SimpleGraph (Fin 46)} [DecidableRel G.Adj]

/-- common neighbours of i and v (for i ∈ N(v): the partner of i inside N(v), if any) -/
abbrev Ain (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj] (v i : Fin 46) : Finset (Fin 46) :=
  univ.filter (fun x => G.Adj i x ∧ G.Adj v x)
/-- the block of i ∈ N(v): N(i) minus N[v] (enc552b/S3 block) -/
abbrev Blk (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj] (v i : Fin 46) : Finset (Fin 46) :=
  univ.filter (fun x => G.Adj i x ∧ (x ≠ v ∧ ¬ G.Adj v x))
/-- vertices outside N[v] -/
abbrev Out (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj] (v : Fin 46) : Finset (Fin 46) :=
  univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)
abbrev Nb (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj] (v : Fin 46) : Finset (Fin 46) :=
  univ.filter (G.Adj v)
/-- union of all blocks -/
abbrev BU (G : SimpleGraph (Fin 46)) [DecidableRel G.Adj] (v : Fin 46) : Finset (Fin 46) :=
  (Nb G v).biUnion (Blk G v)

lemma nbhd_partition (v i : Fin 46) (hi : G.Adj v i) :
    univ.filter (G.Adj i) = ({v} ∪ Ain G v i) ∪ Blk G v i := by
  ext x
  simp only [mem_filter, mem_univ, true_and, mem_union, mem_singleton]
  constructor
  · intro hx
    by_cases h1 : x = v
    · exact Or.inl (Or.inl h1)
    · by_cases h2 : G.Adj v x
      · exact Or.inl (Or.inr ⟨hx, h2⟩)
      · exact Or.inr ⟨hx, h1, h2⟩
  · rintro ((h | h) | h)
    · subst h; exact G.adj_symm hi
    · exact h.1
    · exact h.1

lemma part_disj1 (v i : Fin 46) : Disjoint ({v} : Finset (Fin 46)) (Ain G v i) := by
  rw [disjoint_left]; intro x hx hx2
  simp only [mem_singleton] at hx; subst hx
  simp only [mem_filter, mem_univ, true_and] at hx2
  exact G.loopless.irrefl _ hx2.2

lemma part_disj2 (v i : Fin 46) : Disjoint ({v} ∪ Ain G v i) (Blk G v i) := by
  rw [disjoint_left]; intro x hx hx2
  simp only [mem_union, mem_singleton, mem_filter, mem_univ, true_and] at hx hx2
  rcases hx with h | h
  · exact hx2.2.1 h
  · exact hx2.2.2 h.2

lemma deg_eq (v i : Fin 46) (hi : G.Adj v i) :
    deg G i = 1 + (Ain G v i).card + (Blk G v i).card := by
  unfold deg
  rw [nbhd_partition v i hi, card_union_of_disjoint (part_disj2 v i),
    card_union_of_disjoint (part_disj1 v i), card_singleton]

lemma blk_disjoint (v i j : Fin 46) (hi : G.Adj v i) (hj : G.Adj v j) (hij : i ≠ j) (hC : C4free G) :
    Disjoint (Blk G v i) (Blk G v j) := by
  rw [disjoint_left]; intro x hx hx2
  simp only [mem_filter, mem_univ, true_and] at hx hx2
  have := hC i j hij
  have hsub : ({v, x} : Finset (Fin 46)) ⊆ univ.filter (fun y => G.Adj i y ∧ G.Adj j y) := by
    intro y hy; simp only [mem_insert, mem_singleton] at hy
    simp only [mem_filter, mem_univ, true_and]
    rcases hy with h | h <;> subst h
    · exact ⟨G.adj_symm hi, G.adj_symm hj⟩
    · exact ⟨hx.1, hx2.1⟩
  have h2 := card_le_card hsub
  rw [card_pair (Ne.symm hx.2.1)] at h2
  omega

/-- STEP 1 (triangles). With every vertex at m = 3: vertex v lies in exactly 3 triangles (edgesIn = 3
counts the triangles {v,a,b}, a<b) and exactly 6 of its 7 edges lie in a triangle (enc552c, TRI = 6). -/
theorem tri_edges (hC : C4free G) (v : Fin 46) (h3 : edgesIn G v = 3) :
    ((Nb G v).filter (fun i => (Ain G v i).Nonempty)).card = 6 := by
  have hs := inner_sum (G := G) v
  rw [h3] at hs
  rw [card_filter]
  have hs' : (∑ i ∈ Nb G v, (Ain G v i).card) = 6 := hs
  rw [← hs']
  apply sum_congr rfl
  intro i hi
  simp only [mem_filter, mem_univ, true_and] at hi
  have h1 := inner_le_one hC v i hi
  by_cases hne : (Ain G v i).Nonempty
  · rw [if_pos hne]
    have := hne.card_pos
    have e : (Ain G v i).card = (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card := rfl
    omega
  · rw [if_neg hne]
    rw [not_nonempty_iff_eq_empty] at hne
    rw [hne, card_empty]

/-- STEP 2a (block sizes): each block has size 5 (i matched) or 6 (i unmatched); exactly one block
has size 6; blocks are pairwise disjoint; they cover 36 of the 38 outside vertices: 2 free vertices. -/
theorem block_structure (hC : C4free G) (hreg : ∀ u, deg G u = 7) (v : Fin 46) (h3 : edgesIn G v = 3) :
    (∀ i, G.Adj v i → ((Blk G v i).card = 5 ∧ (Ain G v i).card = 1) ∨
                      ((Blk G v i).card = 6 ∧ (Ain G v i).card = 0)) ∧
    ((Nb G v).filter (fun i => (Blk G v i).card = 6)).card = 1 ∧
    (∀ i j, G.Adj v i → G.Adj v j → i ≠ j → Disjoint (Blk G v i) (Blk G v j)) ∧
    (BU G v).card = 36 ∧ BU G v ⊆ Out G v ∧ (Out G v \ BU G v).card = 2 := by
  have hsz : ∀ i, G.Adj v i → ((Blk G v i).card = 5 ∧ (Ain G v i).card = 1) ∨
      ((Blk G v i).card = 6 ∧ (Ain G v i).card = 0) := by
    intro i hi
    have h1 := deg_eq v i hi
    have h2 := inner_le_one hC v i hi
    rw [hreg i] at h1
    have : (Ain G v i).card = (univ.filter (fun x => G.Adj i x ∧ G.Adj v x)).card := rfl
    omega
  have hs := inner_sum (G := G) v
  rw [h3] at hs
  have hdegv : (Nb G v).card = 7 := hreg v
  -- Σ |Blk| = 36
  have hsumB : ∑ i ∈ Nb G v, (Blk G v i).card = 36 := by
    have : ∑ i ∈ Nb G v, ((Blk G v i).card + (Ain G v i).card) = ∑ i ∈ Nb G v, 6 := by
      apply sum_congr rfl; intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      rcases hsz i hi with h | h <;> omega
    rw [sum_add_distrib, sum_const, hdegv] at this
    have hs' : ∑ i ∈ Nb G v, (Ain G v i).card = 6 := hs
    simp at this; omega
  have hdisj : ∀ i j, G.Adj v i → G.Adj v j → i ≠ j → Disjoint (Blk G v i) (Blk G v j) :=
    fun i j hi hj hij => blk_disjoint v i j hi hj hij hC
  have hU : (BU G v).card = 36 := by
    rw [card_biUnion]
    · exact hsumB
    · intro i hi j hj hij
      simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq, mem_filter] at hi hj
      exact hdisj i j hi hj hij
  have hsub : BU G v ⊆ Out G v := by
    intro x hx
    simp only [mem_biUnion, mem_filter, mem_univ, true_and] at hx ⊢
    obtain ⟨_, _, h⟩ := hx; exact h.2
  have hout := outside_card (G := G) v
  rw [hreg v] at hout
  refine ⟨hsz, ?_, hdisj, hU, hsub, ?_⟩
  · rw [card_filter]
    have : ∑ i ∈ Nb G v, ((if (Blk G v i).card = 6 then 1 else 0) + (Ain G v i).card)
        = ∑ i ∈ Nb G v, 1 := by
      apply sum_congr rfl; intro i hi; simp only [mem_filter, mem_univ, true_and] at hi
      rcases hsz i hi with h | h <;> simp [h.1, h.2]
    rw [sum_add_distrib, ← card_eq_sum_ones, hdegv] at this
    have hs' : ∑ i ∈ Nb G v, (Ain G v i).card = 6 := hs
    omega
  · rw [card_sdiff_of_subset hsub]
    have : (Out G v).card = 38 := by
      have : (Out G v).card = (univ.filter (fun x => x ≠ v ∧ ¬ G.Adj v x)).card := rfl
      omega
    omega

/-- STEP 2b (inside a block): every vertex of a block has at most one neighbour in the block, and
the in-block degree sum is 4 (size-5 block: 2 disjoint edges + 1 single) or 6 (size-6 block:
3 disjoint edges) - exactly the pair pattern enc552d fixes (up to relabelling inside the block). -/
theorem block_matching_le (hC : C4free G) (v i x : Fin 46) (hx : x ∈ Blk G v i) :
    ((Blk G v i).filter (G.Adj x)).card ≤ 1 := by
  simp only [mem_filter, mem_univ, true_and] at hx
  have := hC x i (fun h => by subst h; exact G.loopless.irrefl _ hx.1)
  refine le_trans (card_le_card ?_) this
  intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢
  exact ⟨hy.2, hy.1.1⟩

theorem block_edges (hC : C4free G) (hreg : ∀ u, deg G u = 7) (v i : Fin 46) (hi : G.Adj v i)
    (h3i : edgesIn G i = 3) :
    ∑ x ∈ Blk G v i, ((Blk G v i).filter (G.Adj x)).card = 6 - 2 * (Ain G v i).card := by
  have hs := inner_sum (G := G) i
  rw [h3i, nbhd_partition v i hi, sum_union (part_disj2 v i), sum_union (part_disj1 v i),
    sum_singleton] at hs
  -- term at v
  have tv : (univ.filter (fun x => G.Adj v x ∧ G.Adj i x)).card = (Ain G v i).card := by
    congr 1; ext y; simp only [mem_filter, mem_univ, true_and]; tauto
  -- terms at partners p ∈ Ain: exactly 1 (namely v)
  have tp : ∀ p ∈ Ain G v i, (univ.filter (fun x => G.Adj p x ∧ G.Adj i x)).card = 1 := by
    intro p hp; simp only [mem_filter, mem_univ, true_and] at hp
    have hle := hC p i (fun h => by subst h; exact G.loopless.irrefl _ hp.1)
    have hv : v ∈ univ.filter (fun x => G.Adj p x ∧ G.Adj i x) := by
      simp only [mem_filter, mem_univ, true_and]; exact ⟨G.adj_symm hp.2, G.adj_symm hi⟩
    have := card_pos.mpr ⟨v, hv⟩
    omega
  -- terms at block vertices: all neighbours inside N(i) lie in the block
  have tb : ∀ x ∈ Blk G v i, (univ.filter (fun y => G.Adj x y ∧ G.Adj i y)).card
      = ((Blk G v i).filter (G.Adj x)).card := by
    intro x hx
    congr 1; ext y
    simp only [mem_filter, mem_univ, true_and] at hx ⊢
    constructor
    · rintro ⟨hxy, hiy⟩
      refine ⟨⟨hiy, ?_, ?_⟩, hxy⟩
      · rintro rfl; exact hx.2.2 (G.adj_symm hxy)
      · intro hvy
        -- y is a partner of i; then y has two common neighbours with i: v and x
        have hle := hC y i (fun h => by subst h; exact G.loopless.irrefl _ hiy)
        have hsub : ({v, x} : Finset (Fin 46)) ⊆ univ.filter (fun z => G.Adj y z ∧ G.Adj i z) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          simp only [mem_filter, mem_univ, true_and]
          rcases hz with h | h <;> subst h
          · exact ⟨G.adj_symm hvy, G.adj_symm hi⟩
          · exact ⟨G.adj_symm hxy, hx.1⟩
        have h2 := card_le_card hsub
        rw [card_pair (Ne.symm hx.2.1)] at h2
        omega
    · rintro ⟨⟨hiy, _, _⟩, hxy⟩; exact ⟨hxy, hiy⟩
  rw [tv, sum_congr rfl tp, sum_const, smul_eq_mul, mul_one, sum_congr rfl tb] at hs
  omega

/-- STEP 3: a free vertex f (outside N[v], in no block) has all its neighbours outside N[v],
at most one neighbour in each block, and every neighbour is in a block or is the other free vertex. -/
theorem free_vertex (hC : C4free G) (v f : Fin 46) (hf : f ∈ Out G v \ BU G v) :
    (∀ i, G.Adj v i → ((Blk G v i).filter (G.Adj f)).card ≤ 1) ∧
    (∀ y, G.Adj f y → y ∈ BU G v ∨ y ∈ (Out G v \ BU G v).erase f) := by
  simp only [mem_sdiff, mem_filter, mem_univ, true_and, mem_biUnion, not_exists, not_and] at hf
  obtain ⟨⟨hfv, hnadj⟩, hnot⟩ := hf
  -- f is adjacent to no vertex of N(v)
  have hnoN : ∀ i, G.Adj v i → ¬ G.Adj i f := fun i hi hif => by have h := hnot i hi hif; tauto
  refine ⟨fun i hi => ?_, fun y hy => ?_⟩
  · have hfi : f ≠ i := fun h => by subst h; exact hnadj hi
    have := hC f i hfi
    refine le_trans (card_le_card ?_) this
    intro y hy; simp only [mem_filter, mem_univ, true_and] at hy ⊢
    exact ⟨hy.2, hy.1.1⟩
  · have hyv : y ≠ v := fun h => by subst h; exact hnadj (G.adj_symm hy)
    have hyn : ¬ G.Adj v y := fun h => hnoN y h (G.adj_symm hy)
    by_cases hb : y ∈ BU G v
    · exact Or.inl hb
    · right
      simp only [mem_erase, mem_sdiff, mem_filter, mem_univ, true_and]
      exact ⟨G.ne_of_adj hy |>.symm, ⟨hyv, hyn⟩, hb⟩

end R552Count

#print axioms R552Count.tri_edges
#print axioms R552Count.block_structure
#print axioms R552Count.block_matching_le
#print axioms R552Count.block_edges
#print axioms R552Count.free_vertex
