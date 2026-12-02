module

public import SingletonTransfer.Density.VertexPairLinkGeometry
public import SingletonTransfer.Density.CofaceLinkConcentration

/-!
# Expected vertex–pair deficit and its bounded differences

Each injective pair uses the proved conditional link estimate. Exactly
`n` repeated pair assignments contribute the collision correction. The
deficit is the largest rectangle shortfall, so changing one face color
changes it by no more than the usual ordered-edge influence bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open TestSystem

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem splitDefect_abs_le_of_count_bound (G H : KGraph k V) (s : Fin k)
    (A : Finset V) (d B : ℝ)
    (hcount : ∀ K : Finset (OtherPositions s → V),
      |(G.splitEdgeCount s A K : ℝ) - H.splitEdgeCount s A K| ≤ B) :
    |G.splitDefect s A d - H.splitDefect s A d| ≤ B := by
  let KG := Finset.univ.filter (fun y => (G.splitLink s A y).card < d * A.card)
  let KH := Finset.univ.filter (fun y => (H.splitLink s A y).card < d * A.card)
  have hG := G.splitDefect_eq_shortfall s A d
  have hH := H.splitDefect_eq_shortfall s A d
  change G.splitDefect s A d = d * A.card * KG.card - G.splitEdgeCount s A KG at hG
  change H.splitDefect s A d = d * A.card * KH.card - H.splitEdgeCount s A KH at hH
  have hGc := abs_le.mp (hcount KG)
  have hHc := abs_le.mp (hcount KH)
  have hHG := H.split_rectangle_shortfall_le_defect s A KG d
  have hGH := G.split_rectangle_shortfall_le_defect s A KH d
  exact abs_le.mpr ⟨by linarith only [hH, hGH, hHc.2],
    by linarith only [hG, hHG, hGc.1]⟩

end SingletonTransfer.KGraph

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel TestSystem

universe u
variable {n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

theorem mean_splitDefect_le (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n) {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast w d)
    (s : Fin 3) (A : Finset (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    mean (piWeight (fun _ : Face 2 (Fin n) => w))
      (fun χ => (P.graphOfFaceColours χ).splitDefect s A d) ≤
        (n : ℝ) ^ 2 * (3 + ε * n + n * Real.exp (-ε ^ 2 * n)) := by
  let μ := piWeight (fun _ : Face 2 (Fin n) => w)
  let B : ℝ := 2 + ε * n + n * Real.exp (-ε ^ 2 * n)
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hμ : IsProbabilityWeight μ := isProbabilityWeight_pi (fun _ : Face 2 (Fin n) => hw)
  have hnR : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hpoint (y : OtherPositions s → Fin n) :
      mean μ (fun χ => max 0 (d * A.card -
        ((P.graphOfFaceColours χ).splitLink s A y).card)) ≤
      B + if Function.Injective y then (0 : ℝ) else n := by
    by_cases hy : Function.Injective y
    · simp only [hy, ↓reduceIte, add_zero, KGraph.splitLink_eq_cofaceLink _ _ _ _ hy]
      exact mean_cofaceLink_deficit_le P hw hn hd0 hd1 hd (otherTupleFace s y hy) A hε
    · simp only [hy, ↓reduceIte, KGraph.splitLink_empty_of_not_injective _ _ _ _ hy,
        Finset.card_empty, Nat.cast_zero, sub_zero, mean_const hμ]
      have hcard : (A.card : ℝ) ≤ n := by
        exact_mod_cast (show A.card ≤ n by simpa only [Fintype.card_fin] using Finset.card_le_univ A)
      have hmul := mul_le_mul_of_nonneg_right hd1 (Nat.cast_nonneg A.card)
      have hbound : max 0 (d * A.card) ≤ (n : ℝ) :=
        max_le hnR (by linarith only [hcard, hmul])
      exact hbound.trans (by linarith only [hB])
  change mean μ (fun χ => ∑ y : OtherPositions s → Fin n,
    max 0 (d * A.card - ((P.graphOfFaceColours χ).splitLink s A y).card)) ≤ _
  rw [mean_sum]
  calc
    _ ≤ ∑ y : OtherPositions s → Fin n, (B + if Function.Injective y then (0 : ℝ) else n) :=
      Finset.sum_le_sum (fun y _ => hpoint y)
    _ = (n : ℝ) ^ 2 * B + (n : ℝ) ^ 2 := by
      rw [Finset.sum_add_distrib]
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        card_otherPositions, Nat.reduceSub, Nat.cast_pow, nsmul_eq_mul]
      have he : (∑ y : OtherPositions s → Fin n,
          if Function.Injective y then (0 : ℝ) else n) = (n : ℝ) ^ 2 := by
        have heq (y : OtherPositions s → Fin n) :
            (if Function.Injective y then (0 : ℝ) else n) =
              if ¬ Function.Injective y then (n : ℝ) else 0 := by
          by_cases hy : Function.Injective y <;> simp only [hy, not_true_eq_false,
            not_false_eq_true, ↓reduceIte]
        simp_rw [heq]
        rw [← Finset.sum_filter]
        simp only [Finset.sum_const, card_noninjective_otherPositions, nsmul_eq_mul]
        ring
      rw [he]
    _ = _ := by dsimp [B]; ring

omit [Fintype C] in
theorem faceColours_splitDefect_bounded_difference (P : Palette 3 C)
    (χ : Face 2 (Fin n) → C) (b : Face 2 (Fin n)) (c : C)
    (s : Fin 3) (A : Finset (Fin n)) (d : ℝ) :
    |(P.graphOfFaceColours χ).splitDefect s A d -
      (P.graphOfFaceColours (Function.update χ b c)).splitDefect s A d| ≤ 6 * n := by
  apply KGraph.splitDefect_abs_le_of_count_bound
  intro B
  have h := faceColours_edgeCount_bounded_difference P (by decide : 0 < 3)
    (splitCoordinate s) (splitRelations s A B) χ b c
  norm_num only [TestSystem.edgeCount, domain_splitRelations, KGraph.splitEdgeCount,
    Fintype.card_fin, Nat.factorial] at h
  exact h

end SingletonTransfer.Palette
