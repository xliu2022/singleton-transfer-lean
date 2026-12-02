module

public import SingletonTransfer.Density.FaceSampling
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Nat.Choose.Bounds

/-!
# The effect of changing one face colour

A changed `(k-1)`-face affects only the edges containing that face. There
are at most `n` such unordered edges and at most `k! n` ordered edge tuples.
The same bound holds after restricting to any coordinate-test domain.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

universe u v
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

namespace KGraph

/-- The graph of all one-vertex extensions of a specified face. -/
def cofaceGraph (s : Face (k - 1) V) (hk : 0 < k) : KGraph k V where
  edges := (Finset.univ.filter fun v => v ∉ s.val).image fun v => insert v s.val
  uniform := by
    intro e he
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_insert_of_notMem (Finset.mem_filter.mp hv).2, s.property]
    omega

theorem mem_cofaceGraph (s : Face (k - 1) V) (hk : 0 < k) (e : Finset V) :
    e ∈ (cofaceGraph s hk).edges ↔ e.card = k ∧ s.val ⊆ e := by
  constructor
  · intro he
    refine ⟨(cofaceGraph s hk).uniform _ he, ?_⟩
    obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp he
    exact Finset.subset_insert _ _
  · rintro ⟨he, hs⟩
    obtain ⟨v, hv, hve⟩ := Finset.exists_eq_insert_iff.mpr
      (show s.val ⊆ e ∧ s.val.card + 1 = e.card from
        ⟨hs, by rw [s.property, he]; omega⟩)
    exact Finset.mem_image.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩, hve⟩

theorem card_cofaceGraph_le (s : Face (k - 1) V) (hk : 0 < k) :
    (cofaceGraph s hk).edges.card ≤ Fintype.card V := by
  exact (Finset.card_image_le).trans (Finset.card_le_univ _)

theorem card_cofaceGraph_ordered_le (s : Face (k - 1) V) (hk : 0 < k) :
    (cofaceGraph s hk).toPalette.tuples.card ≤ k.factorial * Fintype.card V := by
  rw [card_toPalette]
  exact Nat.mul_le_mul_left _ (card_cofaceGraph_le s hk)

end KGraph

namespace Palette

variable {C : Type v} [LinearOrder V] [DecidableEq C]

/-- Changing a face outside an edge leaves the edge decision unchanged. -/
theorem faceColours_update_edge_iff (P : Palette k C) (χ : Face (k - 1) V → C)
    (s : Face (k - 1) V) (c : C) (e : Finset V) (he : e.card = k)
    (hs : ¬s.val ⊆ e) :
    e ∈ (P.graphOfFaceColours (Function.update χ s c)).edges ↔
      e ∈ (P.graphOfFaceColours χ).edges := by
  rw [mem_graphOfFaceColours P _ e he, mem_graphOfFaceColours P _ e he]
  have htuple : Function.update χ s c ∘ KGraph.faceTuple e he =
      χ ∘ KGraph.faceTuple e he := by
    funext i
    apply Function.update_of_ne
    intro hi
    exact hs (hi ▸ KGraph.faceTuple_subset e he i)
  rw [htuple]

/-- One face coordinate changes any ordered test count by at most `k! n`. -/
theorem faceColours_edgeCount_bounded_difference (P : Palette k C)
    (hk : 0 < k) (S : TestSystem k) (Q : TestSystem.Relations S V)
    (χ : Face (k - 1) V → C) (s : Face (k - 1) V) (c : C) :
    |(TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) -
      TestSystem.edgeCount (P.graphOfFaceColours (Function.update χ s c)) S Q| ≤
      (k.factorial : ℝ) * Fintype.card V := by
  classical
  let G := P.graphOfFaceColours χ
  let H := P.graphOfFaceColours (Function.update χ s c)
  let J := KGraph.cofaceGraph s hk
  let D := TestSystem.domain S Q
  have hcount (K : KGraph k V) : (TestSystem.edgeCount K S Q : ℝ) =
      ∑ x ∈ D, if x ∈ K.toPalette.tuples then (1 : ℝ) else 0 := by
    rw [← Finset.sum_filter]
    simp [TestSystem.edgeCount, D]
  have hpoint (x : Fin k → V) :
      |(if x ∈ G.toPalette.tuples then (1 : ℝ) else 0) -
        (if x ∈ H.toPalette.tuples then (1 : ℝ) else 0)| ≤
        if x ∈ J.toPalette.tuples then (1 : ℝ) else 0 := by
    by_cases hx : Function.Injective x
    · have he := KGraph.tupleEdge_card x hx
      by_cases hs : s.val ⊆ KGraph.tupleEdge x
      · have hJ : x ∈ J.toPalette.tuples := KGraph.mem_toPalette.mpr
          ((KGraph.mem_cofaceGraph s hk _).mpr ⟨he, hs⟩)
        rw [ite_eq_left hJ]
        split_ifs <;> norm_num
      · have hsame : x ∈ H.toPalette.tuples ↔ x ∈ G.toPalette.tuples := by
          simp only [KGraph.mem_toPalette, G, H]
          exact faceColours_update_edge_iff P χ s c _ he hs
        simp only [hsame, sub_self, abs_zero]
        split_ifs <;> norm_num
    · have hG : x ∉ G.toPalette.tuples := fun h => hx (G.toPalette_rainbow x h)
      have hH : x ∉ H.toPalette.tuples := fun h => hx (H.toPalette_rainbow x h)
      simp only [ite_eq_right hG, ite_eq_right hH, sub_self, abs_zero]
      split_ifs <;> norm_num
  rw [hcount, hcount, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ x ∈ D, |(if x ∈ G.toPalette.tuples then (1 : ℝ) else 0) -
        (if x ∈ H.toPalette.tuples then (1 : ℝ) else 0)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x ∈ D, if x ∈ J.toPalette.tuples then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun x _ => hpoint x
    _ ≤ ∑ x : Fin k → V, if x ∈ J.toPalette.tuples then (1 : ℝ) else 0 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ D)
      intro x _ _
      split_ifs <;> norm_num
    _ = (J.toPalette.tuples.card : ℝ) := by simp [KGraph.toPalette]
    _ ≤ (k.factorial : ℝ) * Fintype.card V := by
      exact_mod_cast KGraph.card_cofaceGraph_ordered_le s hk

end Palette

namespace FaceSamplingBounds

/-- The sum of squared coordinate influences has order `n^(k+1)`. -/
theorem influence_sum_sq_le (k n : ℕ) :
    (∑ _s : Face (k - 1) (Fin n), ((k.factorial : ℝ) * n) ^ 2) ≤
      ((k.factorial : ℝ) * n) ^ 2 * (n : ℝ) ^ (k - 1) := by
  simp only [Finset.sum_const, Finset.card_univ, Face.card, Fintype.card_fin,
    nsmul_eq_mul]
  have hchoose : (n.choose (k - 1) : ℝ) ≤ (n : ℝ) ^ (k - 1) := by
    exact_mod_cast Nat.choose_le_pow n (k - 1)
  nlinarith [sq_nonneg ((k.factorial : ℝ) * n)]

end FaceSamplingBounds
end SingletonTransfer
