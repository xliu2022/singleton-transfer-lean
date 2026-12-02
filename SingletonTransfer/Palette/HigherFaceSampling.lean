module

public import SingletonTransfer.Palette.HigherFaceCliqueMarginals
public import SingletonTransfer.Hypergraph.AveragedCliqueMarginals
public import SingletonTransfer.Weighted.DependentRestriction

/-! # Independent proper-face labels give actual clique marginals

One full proper-face profile is sampled. Thus all tested top edges read the
same label on every shared lower face. Local allowed probabilities are the
actual marginals of this global experiment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open scoped BigOperators
open WeightedKernel Reduced.Sampling

attribute [local instance] Classical.propDecidable

universe u v

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v}

def graphOfProfile (P : FacePalette k A C) (p : Profile C) : KGraph k A where
  edges := (Finset.univ.filter fun e : Face k A => restrict C p e ∈ P.allowed e).image Subtype.val
  uniform := by
    intro e he
    obtain ⟨f, _, rfl⟩ := Finset.mem_image.mp he
    exact f.property

@[simp] theorem mem_graphOfProfile (P : FacePalette k A C) (p : Profile C) (e : Face k A) :
    e.val ∈ (P.graphOfProfile p).edges ↔ restrict C p e ∈ P.allowed e := by
  classical
  simp only [graphOfProfile, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨f, hf, hfe⟩
    have he : f = e := Subtype.ext hfe
    exact he ▸ hf
  · intro h
    exact ⟨e, h, rfl⟩

theorem graphOfProfile_edges_subset (P : FacePalette k A C) (p : Profile C) :
    (P.graphOfProfile p).edges ⊆ P.support.edges := by
  intro e he
  let E : Face k A := ⟨e, (P.graphOfProfile p).uniform e he⟩
  exact (P.mem_support E).mpr ⟨restrict C p E, (P.mem_graphOfProfile p E).mp he⟩

theorem isClique_of_completeTuple (P : FacePalette k A C) (p : Profile C)
    (t : Fin T → A) (ht : Function.Injective t)
    (hcl : Palette.IsCompleteTuple (P.graphOfProfile p).toPalette t) :
    P.IsClique (KGraph.tupleEdge t) := by
  classical
  refine ⟨p, ?_⟩
  intro e he
  let U : Finset (Fin T) := Finset.univ.filter fun i => t i ∈ e.val
  have himage : U.image t = e.val := by
    ext a
    constructor
    · rintro ha
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      exact (Finset.mem_filter.mp hi).2
    · intro ha
      obtain ⟨i, rfl⟩ := KGraph.mem_tupleEdge.mp (he ha)
      exact Finset.mem_image.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩, rfl⟩
  have hU : U.card = k := by
    rw [← Finset.card_image_of_injective U ht, himage, e.property]
  have h := (KGraph.completeTuple_iff_faces (P.graphOfProfile p) t).mp hcl ⟨U, hU⟩
  rw [himage] at h
  exact (P.mem_graphOfProfile p e).mp h

variable [∀ J, Fintype (C J)]

def edgeProbability (P : FacePalette k A C) (μ : ∀ J, C J → ℝ) (e : Face k A) : ℝ :=
  mass (piWeight (fun J : LocalFace e => μ J.val)) (P.allowed e)

theorem mean_allowed_profile (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (e : Face k A) :
    mean (piWeight μ) (fun p => if e.val ∈ (P.graphOfProfile p).edges then (1 : ℝ) else 0) =
      P.edgeProbability μ e := by
  calc
    _ = mean (piWeight μ) (fun p => indicator (P.allowed e) (restrict C p e)) := by
      apply Finset.sum_congr rfl
      intro p _
      dsimp only []
      by_cases hp : restrict C p e ∈ P.allowed e
      · have he := (P.mem_graphOfProfile p e).mpr hp
        simp only [he, ite_true, indicator, hp]
      · have he : e.val ∉ (P.graphOfProfile p).edges :=
          fun he => hp ((P.mem_graphOfProfile p e).mp he)
        simp only [he, ite_false, indicator, hp]
    _ = _ := by
      have h := mean_restrict_subtype_pi μ hμ (fun J => J.val ⊆ e.val) (indicator (P.allowed e))
      rw [mean_indicator] at h
      convert h using 1
      · apply Finset.sum_congr rfl
        intro p _
        rfl
      · unfold edgeProbability
        rfl

/-- The normalized mean of literal coface degrees in the independent-profile
experiment. For a valid prefix this is the manuscript's averaged codegree. -/
def averageCodegree (P : FacePalette k A C) (μ : ∀ J, C J → ℝ) (U : Finset A) : ℝ :=
  mean (piWeight μ) (fun p => ((P.graphOfProfile p).codegree U : ℝ)) / (Fintype.card A : ℝ)

def HasMinAverageCodegree (P : FacePalette k A C) (μ : ∀ J, C J → ℝ) (d : ℝ) : Prop :=
  ∀ U : Finset A, U.card + 1 = k → d ≤ P.averageCodegree μ U

theorem averageCodegree_le_support (P : FacePalette k A C) (μ : ∀ J, C J → ℝ)
    (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) (U : Finset A) :
    P.averageCodegree μ U ≤ (P.support.codegree U : ℝ) / (Fintype.card A : ℝ) := by
  have hpoint (p : Profile C) : (P.graphOfProfile p).codegree U ≤ P.support.codegree U := by
    apply Finset.card_le_card
    intro a ha
    exact KGraph.mem_neighbors.mpr (P.graphOfProfile_edges_subset p (KGraph.mem_neighbors.mp ha))
  have hmean := mean_mono (isProbabilityWeight_pi hμ).1
    (fun p => (Nat.cast_le.mpr (hpoint p) : ((P.graphOfProfile p).codegree U : ℝ) ≤ _))
  rw [mean_const (isProbabilityWeight_pi hμ)] at hmean
  exact div_le_div_of_nonneg_right hmean (Nat.cast_nonneg _)

theorem HasMinAverageCodegree.support [Nonempty A] {P : FacePalette k A C}
    {μ : ∀ J, C J → ℝ} (hμ : ∀ J, Palette.IsProbabilityWeight (μ J)) {d : ℝ}
    (hP : P.HasMinAverageCodegree μ d) : P.support.HasMinCodegree (d * Fintype.card A) := by
  intro U hU
  have h := (hP U hU).trans (P.averageCodegree_le_support μ hμ U)
  exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp h

theorem uniformCliqueMarginals_of_averageCodegree [Nonempty A]
    (P : FacePalette k A C) (hk : 2 ≤ k) (hkT : k ≤ T)
    (μ : ∀ J, C J → ℝ) (hμ : ∀ J, Palette.IsProbabilityWeight (μ J))
    {r : ℝ} (hr : 0 ≤ r) (hP : P.HasMinAverageCodegree μ (1 - r))
    (hsmall : (T : ℝ) * (T.choose k : ℝ) *
      (r + ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ)) < 1) :
    P.UniformCliqueMarginals T := by
  have hG : KGraph.HasAverageMinCodegree (P.graphOfProfile) (piWeight μ)
      ((1 - r) * Fintype.card A) := by
    intro U hU
    exact (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mp (hP U hU)
  obtain ⟨ν, hν, hsupp, hmarg⟩ := KGraph.exists_exact_clique_marginals_of_averageCodegree
    P.graphOfProfile hk hkT (isProbabilityWeight_pi hμ) hr hG hsmall
  refine ⟨ν, hν, ?_, hmarg⟩
  intro t ht
  obtain ⟨hi, p, hp⟩ := hsupp t ht
  exact (P.mem_cliqueTuples t).mpr ⟨hi, P.isClique_of_completeTuple p t hi hp⟩

end SingletonTransfer.FacePalette
