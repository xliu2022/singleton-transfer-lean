module

public import SingletonTransfer.Constructions.F32Stars

/-! # The finite double-star load inequalities for `F₃,₂`

All counts below are the actual links of a vertex to an injectively embedded
double-centre star. The vertex may itself belong to the star. The geometric
restrictions follow from independent common neighbourhoods, before any
averaging or density limit is taken.
-/

@[expose] public section

namespace SingletonTransfer.F32.StarWitness

open ThreeGraph

universe u
variable {V : Type u} [DecidableEq V] {G : ThreeGraph V} {k : ℕ}

def centerLink (S : StarWitness G 2 k) (z : V) (x : Fin 2) : Finset (Fin k) :=
  Finset.univ.filter fun i => G.Edge z (S.center x) (S.leaf i)

def leafLink (S : StarWitness G 2 k) (z : V) : Finset (Fin k × Fin k) :=
  (Finset.univ : Finset (Fin k)).offDiag.filter fun p =>
    G.Edge z (S.leaf p.1) (S.leaf p.2)

def centerPairIndicator (S : StarWitness G 2 k) (z : V) : ℕ :=
  if G.Edge z (S.center 0) (S.center 1) then 1 else 0

@[simp] theorem mem_centerLink (S : StarWitness G 2 k) (z : V) (x : Fin 2)
    (i : Fin k) : i ∈ S.centerLink z x ↔ G.Edge z (S.center x) (S.leaf i) := by
  simp [centerLink]

@[simp] theorem mem_leafLink (S : StarWitness G 2 k) (z : V) (i j : Fin k) :
    (i, j) ∈ S.leafLink z ↔ i ≠ j ∧ G.Edge z (S.leaf i) (S.leaf j) := by
  simp [leafLink, Finset.mem_offDiag]

theorem centerLink_card_le (S : StarWitness G 2 k) (z : V) (x : Fin 2) :
    (S.centerLink z x).card ≤ k := by
  simpa using (S.centerLink z x).card_le_univ

theorem leafLink_card_le (S : StarWitness G 2 k) (z : V) :
    (S.leafLink z).card ≤ k * (k - 1) := by
  have hh := Finset.card_le_card (Finset.filter_subset
    (fun p : Fin k × Fin k => G.Edge z (S.leaf p.1) (S.leaf p.2))
      (Finset.univ : Finset (Fin k)).offDiag)
  simpa only [leafLink, Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
    Nat.mul_sub_left_distrib, Nat.mul_one] using hh

theorem leafLink_eq_empty_of_centerPair (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V)
    (hc : G.Edge z (S.center 0) (S.center 1)) : S.leafLink z = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  rintro ⟨i, j⟩ hp
  obtain ⟨hij, he⟩ := (S.mem_leafLink z i j).mp hp
  exact hfree.independent_neighborhoods
    ((G.edge_rotate _ _ _).mp (S.edge 0 i j hij))
    ((G.edge_rotate _ _ _).mp (S.edge 1 i j hij))
    ((G.edge_rotate _ _ _).mp he) ((G.edge_rotate _ _ _).mp hc)

theorem centerLink_card_le_one_of_triangle (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V) (x y : Fin 2)
    (hc : G.Edge z (S.center x) (S.center y)) :
    (S.centerLink z x).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  exact hfree.independent_neighborhoods hc
    ((S.mem_centerLink z x i).mp hi) ((S.mem_centerLink z x j).mp hj)
    (S.edge y i j hij)

theorem centerLink_card_le_one_of_centerPair (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V)
    (hc : G.Edge z (S.center 0) (S.center 1)) (x : Fin 2) :
    (S.centerLink z x).card ≤ 1 := by
  fin_cases x
  · exact S.centerLink_card_le_one_of_triangle hfree z 0 1 hc
  · exact S.centerLink_card_le_one_of_triangle hfree z 1 0 ((G.edge_swap_right _ _ _).mp hc)

theorem selected_leaf_is_endpoint (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V) (x : Fin 2) {a i j : Fin k}
    (ha : a ∈ S.centerLink z x) (hlink : G.Edge z (S.leaf i) (S.leaf j)) :
    a = i ∨ a = j := by
  by_contra hh
  push Not at hh
  exact hfree.independent_neighborhoods
    (S.edge x a i hh.1) (S.edge x a j hh.2)
    ((G.edge_rotate _ _ _).mp ((S.mem_centerLink z x a).mp ha))
    ((G.edge_rotate _ _ _).mp hlink)

theorem centerLink_card_le_two_of_leafLink_nonempty (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V) (hL : (S.leafLink z).Nonempty)
    (x : Fin 2) : (S.centerLink z x).card ≤ 2 := by
  obtain ⟨⟨i, j⟩, hp⟩ := hL
  have hlink := ((S.mem_leafLink z i j).mp hp).2
  have hs : S.centerLink z x ⊆ {i, j} := by
    intro a ha
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      S.selected_leaf_is_endpoint hfree z x ha hlink
  exact (Finset.card_le_card hs).trans Finset.card_le_two

theorem linked_partner_unique (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V) (x : Fin 2) {a i j : Fin k}
    (ha : a ∈ S.centerLink z x)
    (hi : G.Edge z (S.leaf a) (S.leaf i))
    (hj : G.Edge z (S.leaf a) (S.leaf j)) : i = j := by
  by_contra hij
  exact hfree.independent_neighborhoods
    ((G.edge_swap_right _ _ _).mp ((S.mem_centerLink z x a).mp ha))
    hi hj (S.edge x i j hij)

theorem leafLink_subset_pair_of_selected_link (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V) (x : Fin 2) {a b : Fin k}
    (ha : a ∈ S.centerLink z x) (hab : G.Edge z (S.leaf a) (S.leaf b)) :
    S.leafLink z ⊆ {(a, b), (b, a)} := by
  rintro ⟨i, j⟩ hp
  have hij := ((S.mem_leafLink z i j).mp hp).2
  rcases S.selected_leaf_is_endpoint hfree z x ha hij with h | h
  · subst i
    have hb := S.linked_partner_unique hfree z x ha hab hij
    subst j
    exact Finset.mem_insert_self _ _
  · subst j
    have hb := S.linked_partner_unique hfree z x ha hab ((G.edge_swap_right _ _ _).mp hij)
    subst i
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)

theorem leafLink_card_le_two_of_selected (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32) (z : V) (x : Fin 2) {a : Fin k}
    (ha : a ∈ S.centerLink z x) : (S.leafLink z).card ≤ 2 := by
  by_cases hL : (S.leafLink z).Nonempty
  · obtain ⟨⟨i, j⟩, hp⟩ := hL
    have hij := ((S.mem_leafLink z i j).mp hp).2
    rcases S.selected_leaf_is_endpoint hfree z x ha hij with h | h
    · subst i
      exact (Finset.card_le_card (S.leafLink_subset_pair_of_selected_link hfree z x ha hij)).trans
        Finset.card_le_two
    · subst j
      exact (Finset.card_le_card (S.leafLink_subset_pair_of_selected_link hfree z x ha
        ((G.edge_swap_right _ _ _).mp hij))).trans Finset.card_le_two
  · have hh : S.leafLink z = ∅ := Finset.not_nonempty_iff_eq_empty.mp hL
    simp [hh]

/-- The pointwise integer-weight form of the first double-star inequality. -/
theorem doubleStar_load_le (S : StarWitness G 2 k) (hk : 3 ≤ k)
    (hfree : G.Free Direct.f32) (z : V) :
    2 * (k - 1) ^ 2 * S.centerPairIndicator z +
      (k - 1) * ((S.centerLink z 0).card + (S.centerLink z 1).card) +
      2 * (S.leafLink z).card ≤ 2 * k * (k - 1) := by
  have hk1 : k - 1 + 1 = k := by omega
  by_cases hc : G.Edge z (S.center 0) (S.center 1)
  · have hL := S.leafLink_eq_empty_of_centerPair hfree z hc
    have h0 := S.centerLink_card_le_one_of_centerPair hfree z hc 0
    have h1 := S.centerLink_card_le_one_of_centerPair hfree z hc 1
    simp only [centerPairIndicator, ite_eq_left hc, hL, Finset.card_empty, mul_one,
      mul_zero, add_zero]
    nlinarith
  · simp only [centerPairIndicator, ite_eq_right hc, mul_zero, zero_add]
    by_cases hL : (S.leafLink z).Nonempty
    · by_cases h0 : (S.centerLink z 0).Nonempty
      · obtain ⟨a, ha⟩ := h0
        have hLL := S.leafLink_card_le_two_of_selected hfree z 0 ha
        have hA := S.centerLink_card_le_two_of_leafLink_nonempty hfree z hL 0
        have hB := S.centerLink_card_le_two_of_leafLink_nonempty hfree z hL 1
        have hsum : (S.centerLink z 0).card + (S.centerLink z 1).card ≤ 4 := by omega
        have hmul := Nat.mul_le_mul_left (k - 1) hsum
        nlinarith
      · by_cases h1 : (S.centerLink z 1).Nonempty
        · obtain ⟨a, ha⟩ := h1
          have hLL := S.leafLink_card_le_two_of_selected hfree z 1 ha
          have hA := S.centerLink_card_le_two_of_leafLink_nonempty hfree z hL 0
          have hB := S.centerLink_card_le_two_of_leafLink_nonempty hfree z hL 1
          have hsum : (S.centerLink z 0).card + (S.centerLink z 1).card ≤ 4 := by omega
          have hmul := Nat.mul_le_mul_left (k - 1) hsum
          nlinarith
        · have he0 := Finset.not_nonempty_iff_eq_empty.mp h0
          have he1 := Finset.not_nonempty_iff_eq_empty.mp h1
          simp only [he0, he1, Finset.card_empty, add_zero, mul_zero, zero_add]
          have hh := S.leafLink_card_le z
          nlinarith only [hh]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hL
      simp only [he, Finset.card_empty, mul_zero, add_zero]
      have hA := S.centerLink_card_le z 0
      have hB := S.centerLink_card_le z 1
      have hh := Nat.mul_le_mul_left (k - 1) (show (S.centerLink z 0).card +
        (S.centerLink z 1).card ≤ 2 * k by omega)
      nlinarith only [hh]

end SingletonTransfer.F32.StarWitness
