import Mathlib
import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Ramsey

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
  symm := ⟨fun i j h => adj_symm i j h⟩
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


namespace R552Lower
open SimpleGraph Finset
theorem no_cycle : ¬ (cycleGraph 4).IsContained G := by
  rintro ⟨f⟩
  exact c4_free (f 0) (f 1) (f 2) (f 3)
    (fun h => (by decide : (0 : Fin 4) ≠ 2) (f.injective h))
    (fun h => (by decide : (1 : Fin 4) ≠ 3) (f.injective h))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 0 1))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 1 2))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 2 3))
    (f.toHom.map_adj (by decide : (cycleGraph 4).Adj 3 0))

theorem no_star : ¬ (completeBipartiteGraph (Fin 1) (Fin 39)).IsContained Gᶜ := by
  classical
  rintro ⟨f⟩
  let v := f (Sum.inl 0)
  let S := (univ : Finset (Fin 39)).image (fun j => f (Sum.inr j))
  have hs : S.card = 39 := by
    change (univ.image (fun j : Fin 39 => f (Sum.inr j))).card = 39
    have hinj : Function.Injective (fun j : Fin 39 => f (Sum.inr j)) := fun a b h => Sum.inr_injective (f.injective h)
    rw [card_image_of_injective _ hinj]
    simp
  have hsub : S ⊆ univ.filter (fun u => u ≠ v ∧ ¬ G.Adj v u) := by
    intro x hx
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    have h := f.toHom.map_adj (show (completeBipartiteGraph (Fin 1) (Fin 39)).Adj (Sum.inl 0) (Sum.inr j) by simp [completeBipartiteGraph])
    rw [compl_adj] at h
    exact mem_filter.mpr ⟨mem_univ _, h.1.symm, h.2⟩
  have h := card_le_card hsub
  have hd := lower_bound_45.2 v
  omega

theorem no_ramsey_at_45 : ¬ (∀ C : SimpleGraph (Fin 45), (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin 39)).IsContained Cᶜ) := by
  intro h
  exact (h G).elim no_cycle no_star
theorem no_ramsey_below_46 (n : ℕ) (hn : n ≤ 45) :
    ¬ (∀ C : SimpleGraph (Fin n), (cycleGraph 4).IsContained C ∨
        (completeBipartiteGraph (Fin 1) (Fin 39)).IsContained Cᶜ) := by
  intro h
  let e : Fin n ↪ Fin 45 := Fin.castLEEmb hn
  rcases h (G.comap e) with hc | hs
  · obtain ⟨f⟩ := hc
    apply no_cycle
    exact ⟨⟨⟨fun x => e (f x), fun ha => f.toHom.map_adj ha⟩,
      e.injective.comp f.injective⟩⟩
  · obtain ⟨f⟩ := hs
    apply no_star
    refine ⟨⟨⟨fun x => e (f x), ?_⟩, e.injective.comp f.injective⟩⟩
    intro x y hxy
    have hh := f.toHom.map_adj hxy
    rw [compl_adj, SimpleGraph.comap_adj] at hh
    exact ⟨fun eq => hh.1 (e.injective eq), hh.2⟩

theorem ramsey_lower (h : { n : ℕ | ∀ C : SimpleGraph (Fin n),
    (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin 39)).IsContained Cᶜ }.Nonempty) :
    46 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 39)) := by
  unfold graphRamsey
  by_contra! hh
  exact no_ramsey_below_46 _ (by omega) (Nat.sInf_mem h)
theorem ramsey_at_80 (C : SimpleGraph (Fin 80)) :
    (cycleGraph 4).IsContained C ∨ (completeBipartiteGraph (Fin 1) (Fin 39)).IsContained Cᶜ := by
  classical
  by_cases h : ∃ v, 39 ≤ Cᶜ.degree v
  · right
    obtain ⟨v,hv⟩ := h
    obtain ⟨T,hT,hcard⟩ := Finset.exists_subset_card_eq hv
    let g := T.orderEmbOfFin hcard
    have hg (i : Fin 39) : Cᶜ.Adj v (g i) :=
      (mem_neighborFinset _ _ _).mp (hT (T.orderEmbOfFin_mem hcard i))
    let f : Fin 1 ⊕ Fin 39 → Fin 80 := Sum.elim (fun _ => v) g
    refine ⟨⟨⟨f, ?_⟩, ?_⟩⟩
    · rintro (a|a) (b|b) hab <;> simp [completeBipartiteGraph] at hab
      · exact hg b
      · exact (hg a).symm
    · rintro (a|a) (b|b) he
      · exact congrArg Sum.inl (Subsingleton.elim a b)
      · exact ((hg b).ne he).elim
      · exact ((hg a).ne he.symm).elim
      · exact congrArg Sum.inr (g.injective he)
  · left
    push Not at h
    have hd (v : Fin 80) : 41 ≤ C.degree v := by
      have hh := degree_compl C (v := v)
      simp only [Fintype.card_fin] at hh
      have := h v
      omega
    let A := C.neighborFinset (0 : Fin 80)
    let B := C.neighborFinset (1 : Fin 80)
    have hA : 41 ≤ A.card := hd 0
    have hB : 41 ≤ B.card := hd 1
    have hU : (A ∪ B).card ≤ 80 := by
      simpa using card_le_card (subset_univ (A ∪ B))
    have hI : 1 < (A ∩ B).card := by
      have := card_union_add_card_inter A B
      omega
    obtain ⟨a,ha,b,hb,hab⟩ := one_lt_card.mp hI
    have h0a : C.Adj 0 a := (mem_neighborFinset _ _ _).mp (mem_inter.mp ha).1
    have h1a : C.Adj 1 a := (mem_neighborFinset _ _ _).mp (mem_inter.mp ha).2
    have h0b : C.Adj 0 b := (mem_neighborFinset _ _ _).mp (mem_inter.mp hb).1
    have h1b : C.Adj 1 b := (mem_neighborFinset _ _ _).mp (mem_inter.mp hb).2
    let f : Fin 4 → Fin 80 := ![0,a,1,b]
    have hi : Function.Injective f := by
      intro i j he
      fin_cases i <;> fin_cases j <;> simp [f] at he ⊢ <;>
        first | exact (h0a.ne he).elim | exact (h0a.ne he.symm).elim
              | exact (h1a.ne he).elim | exact (h1a.ne he.symm).elim
              | exact (h0b.ne he).elim | exact (h0b.ne he.symm).elim
              | exact (h1b.ne he).elim | exact (h1b.ne he.symm).elim
              | exact (hab he).elim | exact (hab he.symm).elim
    refine ⟨⟨⟨f, ?_⟩, hi⟩⟩
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (absurd hij (by decide)) | (simp [f]; first | exact h0a | exact h0a.symm | exact h1a | exact h1a.symm | exact h0b | exact h0b.symm | exact h1b | exact h1b.symm)

theorem ramsey_lower_unconditional :
    46 ≤ graphRamsey (cycleGraph 4) (completeBipartiteGraph (Fin 1) (Fin 39)) :=
  ramsey_lower ⟨80, ramsey_at_80⟩
end R552Lower
#print axioms R552Lower.ramsey_lower_unconditional
#print axioms R552Lower.no_ramsey_at_45
#print axioms R552Lower.no_ramsey_below_46
#print axioms R552Lower.ramsey_lower
