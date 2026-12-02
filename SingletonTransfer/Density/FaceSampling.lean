module

public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Palette.RandomHom
public import SingletonTransfer.Hypergraph.TestSystem
public import SingletonTransfer.Weighted.EmpiricalSampling

/-!
# Random face colours: avoidance and exact expectation

The sampling space consists of assignments to every ambient `(k-1)`-face.
The generated graph is an actual hypergraph. Its ordered test-edge count has
expectation equal to the palette polynomial times the number of injective
tuples in the test domain.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

universe u v w z

namespace KGraph.FaceColouring

variable {k : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w} {D : Type z}
  [∀ i, Fintype (C i)] [LinearOrder V]

/-- Pulling the host order back along a copy rules out every forbidden graph,
including its isolated vertices. -/
theorem freeFamily_of_deficient {F : ∀ i, KGraph k (C i)}
    {P : Palette k D} (hP : Palette.Deficient (Palette.FaceFamily.palette F) P)
    {G : KGraph k V} (χ : FaceColouring G P) : FreeFamily F G := by
  intro i h
  obtain ⟨f⟩ := h
  let : LinearOrder (C i) := LinearOrder.lift' f f.injective
  have hf : StrictMono f := fun _ _ h => h
  exact Palette.FaceFamily.not_colouring_of_deficient F hP i ⟨χ.pullback f hf⟩

end KGraph.FaceColouring

namespace Palette

variable {k : ℕ} {V : Type u} {C : Type v}
  [Fintype V] [LinearOrder V] [Fintype C] [DecidableEq C]

omit [Fintype C] in
theorem graphOfFaceColours_freeFamily {ι : Type w} {D : ι → Type z}
    [∀ i, Fintype (D i)] (F : ∀ i, KGraph k (D i))
    {P : Palette k C} (hP : Deficient (FaceFamily.palette F) P)
    (χ : Face (k - 1) V → C) : KGraph.FreeFamily F (P.graphOfFaceColours χ) :=
  (P.graphOfFaceColours_colouring χ).freeFamily_of_deficient hP

/-- The exact edge probability for an ordered tuple of distinct vertices. -/
theorem sum_faceColour_edge_weight (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (x : Fin k → V) (hx : Function.Injective x) :
    (∑ χ : Face (k - 1) V → C,
      if x ∈ (P.graphOfFaceColours χ).toPalette.tuples then ∏ s, w (χ s) else 0) =
      weightedValue P w := by
  have he := KGraph.tupleEdge_card x hx
  simp only [KGraph.mem_toPalette, mem_graphOfFaceColours P _ _ he]
  exact sum_allowed_restriction_weight P hw (KGraph.faceTuple _ he)
    (KGraph.faceTuple_injective _ he)

/-- Tuples with repetitions contribute no edge, for every face assignment. -/
theorem sum_faceColour_edge_weight_eq (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (x : Fin k → V) :
    (∑ χ : Face (k - 1) V → C,
      if x ∈ (P.graphOfFaceColours χ).toPalette.tuples then ∏ s, w (χ s) else 0) =
      if Function.Injective x then weightedValue P w else 0 := by
  classical
  by_cases hx : Function.Injective x
  · rw [ite_eq_left hx]
    exact sum_faceColour_edge_weight P hw x hx
  · rw [ite_eq_right hx]
    apply Finset.sum_eq_zero
    intro χ _
    exact ite_eq_right (fun h => hx ((P.graphOfFaceColours χ).toPalette_rainbow x h))

/-- Linearity of expectation gives the exact count in any fixed test domain. -/
theorem mean_faceColour_edgeCount (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (S : TestSystem k) (Q : TestSystem.Relations S V) :
    (∑ χ : Face (k - 1) V → C,
      (TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) * ∏ s, w (χ s)) =
      weightedValue P w * ((TestSystem.domain S Q).filter Function.Injective).card := by
  classical
  have hcount (χ : Face (k - 1) V → C) :
      (TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) * ∏ s, w (χ s) =
      ∑ x ∈ TestSystem.domain S Q,
        if x ∈ (P.graphOfFaceColours χ).toPalette.tuples then ∏ s, w (χ s) else 0 := by
    rw [TestSystem.edgeCount, ← Finset.sum_filter]
    simp
  simp_rw [hcount]
  rw [Finset.sum_comm]
  simp_rw [sum_faceColour_edge_weight_eq P hw]
  rw [← Finset.sum_filter]
  simp [mul_comm]

end Palette

namespace Palette

variable {k n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

/-- The birthday correction bounds all repeated tuples, uniformly in the
chosen test relations. -/
theorem mean_faceColour_edgeCount_lower (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n)
    (S : TestSystem k) (Q : TestSystem.Relations S (Fin n)) :
    weightedValue P w * (TestSystem.domain S Q).card -
        (k.choose 2 : ℝ) / n * (n : ℝ) ^ k ≤
      ∑ χ : Face (k - 1) (Fin n) → C,
        (TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) * ∏ s, w (χ s) := by
  classical
  rw [mean_faceColour_edgeCount P hw]
  let D := TestSystem.domain S Q
  let A := D.filter Function.Injective
  let B := (Finset.univ : Finset (Fin k → Fin n)).filter (fun x => ¬Function.Injective x)
  have hD : D.card ≤ A.card + B.card := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := D) (p := Function.Injective)
    have hbad : (D.filter fun x => ¬Function.Injective x).card ≤ B.card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ _))
    dsimp [A]
    omega
  have htotal : (n.descFactorial k : ℝ) + B.card = (n : ℝ) ^ k := by
    have hsplit := Finset.card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin k → Fin n))) (p := Function.Injective)
    rw [WeightedKernel.card_injective_position_maps] at hsplit
    simpa using congrArg (fun a : ℕ => (a : ℝ)) hsplit
  have hnpow : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) _
  have hbirthday := (le_div_iff₀ hnpow).mp
    (WeightedKernel.one_sub_choose_div_le_descFactorial_div_pow hn k)
  have hB : (B.card : ℝ) ≤ (k.choose 2 : ℝ) / n * (n : ℝ) ^ k := by
    nlinarith
  have hd0 := weightedValue_nonneg P hw.1
  have hd1 := weightedValue_le_one P hw
  have hD' : (D.card : ℝ) ≤ (A.card : ℝ) + B.card := by exact_mod_cast hD
  have hmul := mul_le_mul_of_nonneg_left hD' hd0
  have hBmul := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg B.card)
  change weightedValue P w * (D.card : ℝ) -
      (k.choose 2 : ℝ) / n * (n : ℝ) ^ k ≤ weightedValue P w * (A.card : ℝ)
  nlinarith

end Palette

end SingletonTransfer
