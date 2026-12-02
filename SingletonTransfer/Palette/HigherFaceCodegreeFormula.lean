module

public import SingletonTransfer.Palette.HigherFaceSampling

/-! # The literal local-probability formula for face-palette codegree -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u v

variable {k : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)]

def setProbability (P : FacePalette k A C) (μ : ∀ J, C J → ℝ) (E : Finset A) : ℝ :=
  if h : E.card = k then P.edgeProbability μ ⟨E, h⟩ else 0

theorem mean_edge_indicator (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (E : Finset A) :
    mean (piWeight μ) (fun p => if E ∈ (P.graphOfProfile p).edges then (1 : ℝ) else 0) =
      P.setProbability μ E := by
  by_cases hE : E.card = k
  · rw [setProbability, dite_eq_left hE]
    exact P.mean_allowed_profile μ hμ ⟨E, hE⟩
  · have hn (p : Profile C) : E ∉ (P.graphOfProfile p).edges :=
      fun he => hE ((P.graphOfProfile p).uniform E he)
    simp only [hn, ite_false, mean_const (isProbabilityWeight_pi hμ), setProbability, dite_eq_right hE]

theorem mean_codegree_eq_sum (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (U : Finset A) :
    mean (piWeight μ) (fun p => ((P.graphOfProfile p).codegree U : ℝ)) =
      ∑ a, P.setProbability μ (insert a U) := by
  have hc (p : Profile C) : ((P.graphOfProfile p).codegree U : ℝ) =
      ∑ a, if insert a U ∈ (P.graphOfProfile p).edges then (1 : ℝ) else 0 := by
    simp only [KGraph.codegree, KGraph.neighbors, Finset.card_filter, Nat.cast_sum,
      Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
  simp_rw [hc]
  rw [mean_sum]
  exact Finset.sum_congr rfl (fun a _ => P.mean_edge_indicator μ hμ (insert a U))

theorem averageCodegree_eq_sum_local (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (U : Finset A) (hU : U.card + 1 = k) :
    P.averageCodegree μ U =
      (∑ a ∈ Finset.univ \ U, P.setProbability μ (insert a U)) / (Fintype.card A : ℝ) := by
  rw [averageCodegree, mean_codegree_eq_sum P μ hμ]
  congr 1
  symm
  apply Finset.sum_subset Finset.sdiff_subset
  intro a _ ha
  have haU : a ∈ U := by simpa only [Finset.mem_sdiff, Finset.mem_univ, true_and, not_not] using ha
  have hcard : (insert a U).card ≠ k := by rw [Finset.insert_eq_of_mem haU]; omega
  simp only [setProbability, dite_eq_right hcard]

omit [∀ J, Fintype (C J)] in
theorem setProbability_coface (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (U : Finset A) (hU : U.card + 1 = k) (a : A) (ha : a ∉ U) :
    P.setProbability μ (insert a U) = P.edgeProbability μ
      ⟨insert a U, by rw [Finset.card_insert_of_notMem ha, hU]⟩ := by
  unfold setProbability
  rw [dite_eq_left (by rw [Finset.card_insert_of_notMem ha, hU])]

end SingletonTransfer.FacePalette
