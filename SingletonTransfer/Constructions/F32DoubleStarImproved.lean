module

public import SingletonTransfer.Constructions.F32DoubleStarBounds

/-! # The improved double-star load when `K₄³` and a longer star are absent -/

@[expose] public section

namespace SingletonTransfer.F32.StarWitness

open ThreeGraph

universe u
variable {V : Type u} [DecidableEq V] {G : ThreeGraph V} {k : ℕ}

theorem centerLink_card_le_one_of_no_four_edges (S : StarWitness G 2 k)
    (hfree : G.Free Direct.f32)
    (hfour : ∀ a b c d, G.Edge a b c → G.Edge a b d → G.Edge a c d → ¬ G.Edge b c d)
    (z : V) (hL : (S.leafLink z).Nonempty) (x : Fin 2) :
    (S.centerLink z x).card ≤ 1 := by
  obtain ⟨⟨p, q⟩, hpq⟩ := hL
  have he := ((S.mem_leafLink z p q).mp hpq).2
  apply Finset.card_le_one.mpr
  intro i hi j hj
  by_contra hij
  have heij : G.Edge z (S.leaf i) (S.leaf j) := by
    rcases S.selected_leaf_is_endpoint hfree z x hi he with h | h
    · subst i
      rcases S.selected_leaf_is_endpoint hfree z x hj he with h | h
      · exact False.elim (hij h.symm)
      · subst j
        exact he
    · subst i
      rcases S.selected_leaf_is_endpoint hfree z x hj he with h | h
      · subst j
        exact (G.edge_swap_right _ _ _).mp he
      · exact False.elim (hij h.symm)
  exact hfour z (S.center x) (S.leaf i) (S.leaf j)
    ((S.mem_centerLink z x i).mp hi) ((S.mem_centerLink z x j).mp hj)
    heij (S.edge x i j hij)

/-- Selecting all old leaves gives an actual injective longer single-centre star. -/
def singleCenterExtension (S : StarWitness G 2 k) (hk : 0 < k) (z : V) (x : Fin 2)
    (hall : ∀ i, G.Edge z (S.center x) (S.leaf i)) : StarWitness G 1 (k + 1) := by
  have hzc : z ≠ S.center x := (edge_distinct (hall ⟨0, hk⟩)).1
  have hzl (i : Fin k) : z ≠ S.leaf i := (edge_distinct (hall i)).2.1
  let f : Fin 1 ⊕ Fin (k + 1) → V := Sum.elim (fun _ => S.center x) (Fin.cases z S.leaf)
  have hf : Function.Injective f := by
    apply Sum.elim_injective.mpr
    refine ⟨Function.injective_of_subsingleton _, ?_, ?_⟩
    · intro i j hij
      cases i using Fin.cases <;> cases j using Fin.cases
      · rfl
      · exact False.elim (hzl _ hij)
      · exact False.elim (hzl _ hij.symm)
      · exact congrArg Fin.succ (S.leaf_injective hij)
    · intro _ i
      cases i using Fin.cases
      · exact hzc.symm
      · exact S.center_ne_leaf _ _
  refine ⟨⟨f, hf⟩, ?_⟩
  intro _ i j hij
  change G.Edge (S.center x) (Fin.cases z S.leaf i) (Fin.cases z S.leaf j)
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact False.elim (hij rfl)
  · exact (G.edge_swap_left _ _ _).mp (hall _)
  · exact (G.edge_swap_right _ _ _).mp ((G.edge_swap_left _ _ _).mp (hall _))
  · exact S.edge _ _ _ (fun h => hij (congrArg Fin.succ h))

theorem centerLink_card_le_of_no_longer_star (S : StarWitness G 2 k) (hk : 0 < k)
    (hstar : G.Free (star 1 (k + 1))) (z : V) (x : Fin 2) :
    (S.centerLink z x).card ≤ k - 1 := by
  have hle := S.centerLink_card_le z x
  by_contra hh
  have hcard : (S.centerLink z x).card = k := by omega
  have huniv : S.centerLink z x = Finset.univ :=
    (S.centerLink z x).eq_univ_of_card (by simpa using hcard)
  have hall (i : Fin k) : G.Edge z (S.center x) (S.leaf i) :=
    (S.mem_centerLink z x i).mp (by rw [huniv]; exact Finset.mem_univ _)
  exact hstar ⟨(S.singleCenterExtension hk z x hall).embedding⟩

/-- The pointwise integer-weight form of the second double-star inequality. -/
theorem doubleStar_improved_load_le (S : StarWitness G 2 k) (hk : 3 ≤ k)
    (hfree : G.Free Direct.f32)
    (hfour : ∀ a b c d, G.Edge a b c → G.Edge a b d → G.Edge a c d → ¬ G.Edge b c d)
    (hstar : G.Free (star 1 (k + 1))) (z : V) :
    2 * k * (k - 2) * S.centerPairIndicator z +
      k * ((S.centerLink z 0).card + (S.centerLink z 1).card) +
      2 * (S.leafLink z).card ≤ 2 * k * (k - 1) := by
  have hk1 : k - 1 + 1 = k := by omega
  have hk2 : k - 2 + 2 = k := by omega
  by_cases hc : G.Edge z (S.center 0) (S.center 1)
  · have hL := S.leafLink_eq_empty_of_centerPair hfree z hc
    have h0 := S.centerLink_card_le_one_of_centerPair hfree z hc 0
    have h1 := S.centerLink_card_le_one_of_centerPair hfree z hc 1
    simp only [centerPairIndicator, ite_eq_left hc, hL, Finset.card_empty, mul_one,
      mul_zero, add_zero]
    have hh := Nat.mul_le_mul_left k (show (S.centerLink z 0).card +
      (S.centerLink z 1).card ≤ 2 by omega)
    nlinarith only [hk1, hk2, hh]
  · simp only [centerPairIndicator, ite_eq_right hc, mul_zero, zero_add]
    by_cases hL : (S.leafLink z).Nonempty
    · by_cases h0 : (S.centerLink z 0).Nonempty
      · obtain ⟨a, ha⟩ := h0
        have hLL := S.leafLink_card_le_two_of_selected hfree z 0 ha
        have hA := S.centerLink_card_le_one_of_no_four_edges hfree hfour z hL 0
        have hB := S.centerLink_card_le_one_of_no_four_edges hfree hfour z hL 1
        have hsum : (S.centerLink z 0).card + (S.centerLink z 1).card ≤ 2 := by omega
        have hmul := Nat.mul_le_mul_left k hsum
        nlinarith
      · by_cases h1 : (S.centerLink z 1).Nonempty
        · obtain ⟨a, ha⟩ := h1
          have hLL := S.leafLink_card_le_two_of_selected hfree z 1 ha
          have hA := S.centerLink_card_le_one_of_no_four_edges hfree hfour z hL 0
          have hB := S.centerLink_card_le_one_of_no_four_edges hfree hfour z hL 1
          have hsum : (S.centerLink z 0).card + (S.centerLink z 1).card ≤ 2 := by omega
          have hmul := Nat.mul_le_mul_left k hsum
          nlinarith
        · have he0 := Finset.not_nonempty_iff_eq_empty.mp h0
          have he1 := Finset.not_nonempty_iff_eq_empty.mp h1
          simp only [he0, he1, Finset.card_empty, add_zero, mul_zero, zero_add]
          have hh := S.leafLink_card_le z
          nlinarith only [hh]
    · have he := Finset.not_nonempty_iff_eq_empty.mp hL
      simp only [he, Finset.card_empty, mul_zero, add_zero]
      have hA := S.centerLink_card_le_of_no_longer_star (by omega) hstar z 0
      have hB := S.centerLink_card_le_of_no_longer_star (by omega) hstar z 1
      have hh := Nat.mul_le_mul_left k (show (S.centerLink z 0).card +
        (S.centerLink z 1).card ≤ 2 * (k - 1) by omega)
      nlinarith only [hh]

end SingletonTransfer.F32.StarWitness
