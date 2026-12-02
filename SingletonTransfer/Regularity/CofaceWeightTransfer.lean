module

public import SingletonTransfer.Regularity.RankHostCofaceDensity
public import SingletonTransfer.Density.FacePrefixAveraging

/-! # Transferring actual host coface density through controlled profile losses -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open Finset LocalVertices TestSystem SamplingProbability FacePrefixAveraging
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

omit [Fintype Host] in
theorem crossingCount_zero_of_card_ne (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (X : Finset S.Index) (hX : X.card ≠ r + 2) :
    S.crossingCount G X = 0 := by
  unfold crossingCount
  rw [card_eq_zero]
  apply filter_eq_empty_iff.mpr
  intro x _ hx
  have hc := G.uniform _ hx
  rw [card_image_of_injective _ S.embedding.injective, card_toEdge] at hc
  exact hX hc

omit [Fintype Host] in
theorem crossingDensity_zero_of_card_ne (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (X : Finset S.Index) (hX : X.card ≠ r + 2) :
    S.crossingDensity G X = 0 := by
  simp only [crossingDensity, S.crossingCount_zero_of_card_ne G X hX, Nat.cast_zero, zero_div]

theorem originalHost_prefix_weight_mean_lower (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) {tests : TestSystem (r + 2)} {d η ρ κ σ τ : ℝ}
    (hG : G.TestDense tests d η) (f : Fin (r + 2))
    (hf : Avoids tests f) (hc : CoversOthers tests f)
    (hρ : S.DiscardBudget ρ) (hρd : ρ ≤ d)
    (herror : η * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      κ * Fintype.card S.Index * (S.order : ℝ) ^ (r + 2))
    (w : Finset S.Index → ℝ) (hw : ∀ X, 0 ≤ w X)
    (b : Face (r + 2) S.Index → ℝ) (hσ : 0 ≤ σ) (hτ : 0 ≤ τ)
    (hloss : ∀ E : Face (r + 2) S.Index,
      S.crossingDensity G E.val ≤ w E.val + σ + τ + (1 + σ) * b E)
    (x : OtherPositions f → S.Index) (hx : Function.Injective x) :
    d - ρ - κ - (r + 1 : ℕ) / (Fintype.card S.Index : ℝ) - σ - τ -
        (1 + σ) * prefixMean b f x ≤
      finiteMean (fun i => w (insert i (KGraph.prefixEdge f x))) := by
  let X := KGraph.prefixEdge f x
  have hX : X.card = r + 1 := by
    have h := KGraph.card_prefixEdge f x hx
    change X.card = r + 2 - 1 at h
    omega
  let E : Face (r + 1) S.Index := ⟨X, hX⟩
  have hbase := S.originalHost_coface_density_sum_lower G hG f hf hc hρ hρd herror E
  have hzero (i : S.Index) (hi : i ∈ X) : S.crossingDensity G (insert i X) = 0 := by
    rw [insert_eq_of_mem hi]
    exact S.crossingDensity_zero_of_card_ne G X (by omega)
  have hall : (∑ i ∈ univ \ X, S.crossingDensity G (insert i X)) =
      ∑ i, S.crossingDensity G (insert i X) := by
    apply sum_subset sdiff_subset
    intro i _ hi
    exact hzero i (by simpa only [mem_sdiff, mem_univ, true_and, not_not] using hi)
  change (d - ρ - κ) * Fintype.card S.Index - (r + 1 : ℕ) ≤
    ∑ i ∈ univ \ X, S.crossingDensity G (insert i X) at hbase
  rw [hall] at hbase
  have hpoint (i : S.Index) : S.crossingDensity G (insert i X) ≤
      w (insert i X) + σ + τ + (1 + σ) * setWeight b (insert i X) := by
    by_cases hi : i ∈ X
    · have hbad : (insert i X).card ≠ r + 2 := by rw [insert_eq_of_mem hi, hX]; omega
      rw [hzero i hi, setWeight, dite_eq_right hbad, mul_zero, add_zero]
      linarith [hw (insert i X)]
    · have hcard : (insert i X).card = r + 2 := by rw [card_insert_of_notMem hi, hX]
      simpa only [setWeight, dite_eq_left hcard] using hloss ⟨insert i X, hcard⟩
  have hsum := sum_le_sum (fun i (_ : i ∈ (univ : Finset S.Index)) => hpoint i)
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum] at hsum
  have hstep : (d - ρ - κ) * Fintype.card S.Index - (r + 1 : ℕ) -
      (σ + τ) * Fintype.card S.Index - (1 + σ) * ∑ i, setWeight b (insert i X) ≤
        ∑ i, w (insert i X) := by linarith
  have ht : (0 : ℝ) < Fintype.card S.Index := Nat.cast_pos.mpr S.index_pos
  change d - ρ - κ - (r + 1 : ℕ) / (Fintype.card S.Index : ℝ) - σ - τ -
    (1 + σ) * ((∑ i, setWeight b (insert i X)) / Fintype.card S.Index) ≤
      (∑ i, w (insert i X)) / Fintype.card S.Index
  calc
    _ = ((d - ρ - κ) * Fintype.card S.Index - (r + 1 : ℕ) -
        (σ + τ) * Fintype.card S.Index - (1 + σ) * ∑ i, setWeight b (insert i X)) /
          Fintype.card S.Index := by field_simp; ring
    _ ≤ _ := div_le_div_of_nonneg_right hstep ht.le

end SingletonTransfer.Regularity.RankHostGeometry
