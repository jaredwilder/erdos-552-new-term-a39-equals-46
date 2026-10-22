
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
    · subst h; exact G.symm hi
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
    · exact ⟨G.symm hi, G.symm hj⟩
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
      simp only [mem_filter, mem_univ, true_and]; exact ⟨G.symm hp.2, G.symm hi⟩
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
      · rintro rfl; exact hx.2.2 (G.symm hxy)
      · intro hvy
        -- y is a partner of i; then y has two common neighbours with i: v and x
        have hle := hC y i (fun h => by subst h; exact G.loopless.irrefl _ hiy)
        have hsub : ({v, x} : Finset (Fin 46)) ⊆ univ.filter (fun z => G.Adj y z ∧ G.Adj i z) := by
          intro z hz; simp only [mem_insert, mem_singleton] at hz
          simp only [mem_filter, mem_univ, true_and]
          rcases hz with h | h <;> subst h
          · exact ⟨G.symm hvy, G.symm hi⟩
          · exact ⟨G.symm hxy, hx.1⟩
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
  · have hyv : y ≠ v := fun h => by subst h; exact hnadj (G.symm hy)
    have hyn : ¬ G.Adj v y := fun h => hnoN y h (G.symm hy)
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
