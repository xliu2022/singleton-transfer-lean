module

public import SingletonTransfer.Structure.SubsetArrayModel
public import SingletonTransfer.Structure.UniversalKernelSampler

/-!
# Actual subset-coordinate representation at rank zero

A rank-zero array has exactly one coordinate, indexed by the empty face.
Its arbitrary probability law is therefore sampled from one genuine uniform
coordinate using the universal probability-law sampler.  The measurable
functions, their pointwise symmetry, and the full generated array law are
proved here.  Exchangeability is not needed at this base rank.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory Function
open scoped unitInterval

universe u v

/-- The unique face of a rank-zero array. -/
def rankZeroFace (V : Type u) : Face 0 V := ⟨∅, by simp⟩

theorem eq_rankZeroFace {V : Type u} (e : Face 0 V) : e = rankZeroFace V := by
  apply Subtype.ext
  exact Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero e.property)

/-- Evaluating the empty coordinate is an actual measurable equivalence
between rank-zero arrays and their color space. -/
def rankZeroArrayEquiv (V : Type u) (C : Type v) [MeasurableSpace C] :
    Array 0 V C ≃ᵐ C where
  toFun x := x (rankZeroFace V)
  invFun c := fun _ => c
  left_inv x := by
    funext e
    exact congrArg x (eq_rankZeroFace e).symm
  right_inv _ := rfl
  measurable_toFun := measurable_pi_apply _
  measurable_invFun := .of_eval fun _ => measurable_id

@[simp] theorem rankZeroArrayEquiv_apply {V : Type u} {C : Type v}
    [MeasurableSpace C] (x : Array 0 V C) :
    rankZeroArrayEquiv V C x = x (rankZeroFace V) := rfl

@[simp] theorem rankZeroArrayEquiv_symm_apply {V : Type u} {C : Type v}
    [MeasurableSpace C] (c : C) (e : Face 0 V) :
    (rankZeroArrayEquiv V C).symm c e = c := rfl

section Model

variable {C : Type v} [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]

/-- A genuine rank-zero model: the empty uniform coordinate is sampled
according to the prescribed color law. -/
def zeroRankModel (ν : ProbabilityMeasure C) : SubsetArrayModel 0 C where
  value r _ u := UniversalKernelSampler.sampler C ν (u ⟨∅, by simp⟩)
  measurable_value _ _ :=
    (UniversalKernelSampler.measurable_sampler_section C ν).comp (measurable_pi_apply _)
  symmetric r _ p u := by
    apply congrArg (UniversalKernelSampler.sampler C ν)
    change u (mapFace p.toEmbedding (⟨∅, by simp⟩ : Face r (Fin r))) = u ⟨∅, by simp⟩
    change u ⟨(∅ : Finset (Fin r)).image p, _⟩ = u ⟨∅, _⟩
    simp only [Finset.image_empty]

/-- The concrete sample on any vertex set depends on exactly the empty
uniform coordinate. -/
theorem zeroRankModel_sample {V : Type u} [DecidableEq V]
    (ν : ProbabilityMeasure C) (u : Array 0 V I) (e : Face 0 V) :
    (zeroRankModel ν).sample u e =
      UniversalKernelSampler.sampler C ν (u (rankZeroFace V)) := by
  change UniversalKernelSampler.sampler C ν
    (u (mapFace (SubsetArrayModel.enumeration e)
      (SubsetArrayModel.raiseFace e.property ⟨∅, by simp⟩))) = _
  apply congrArg (UniversalKernelSampler.sampler C ν)
  exact congrArg u (eq_rankZeroFace _)

/-- The full generated rank-zero law is the push-forward of the prescribed
color law by the inverse of the empty-coordinate equivalence. -/
theorem zeroRankModel_infiniteSampleLaw (ν : ProbabilityMeasure C)
    (V : Type u) [DecidableEq V] :
    (zeroRankModel ν).infiniteSampleLaw V =
      (ν : Measure C).map (rankZeroArrayEquiv V C).symm := by
  have hs : (zeroRankModel ν).sample (V := V) =
      (rankZeroArrayEquiv V C).symm ∘
        (UniversalKernelSampler.sampler C ν ∘ fun u : Array 0 V I => u (rankZeroFace V)) := by
    funext u e
    exact zeroRankModel_sample ν u e
  rw [SubsetArrayModel.infiniteSampleLaw, hs,
    ← Measure.map_map (rankZeroArrayEquiv V C).symm.measurable
      ((UniversalKernelSampler.measurable_sampler_section C ν).comp
        (measurable_pi_apply (rankZeroFace V))),
    ← Measure.map_map (UniversalKernelSampler.measurable_sampler_section C ν)
      (measurable_pi_apply (rankZeroFace V)),
    Measure.infinitePi_map_eval, UniversalKernelSampler.sampler_map]

/-- The rank-zero model selected directly from an actual array law. -/
def zeroRankModelOfLaw {V : Type u} (μ : Measure (Array 0 V C)) [IsProbabilityMeasure μ] :
    SubsetArrayModel 0 C :=
  zeroRankModel ⟨μ.map (rankZeroArrayEquiv V C), inferInstance⟩

/-- The explicitly defined model has precisely the given full array law. -/
theorem zeroRankModelOfLaw_infiniteSampleLaw {V : Type u} [DecidableEq V]
    (μ : Measure (Array 0 V C)) [IsProbabilityMeasure μ] :
    (zeroRankModelOfLaw μ).infiniteSampleLaw V = μ := by
  exact (zeroRankModel_infiniteSampleLaw
    (⟨μ.map (rankZeroArrayEquiv V C), inferInstance⟩ : ProbabilityMeasure C) V).trans
      (rankZeroArrayEquiv V C).map_symm_map

/-- Rank-zero representation exists for every actual probability law,
without an exchangeability assumption and on any vertex type. -/
theorem exists_rankZeroModel {V : Type u} [DecidableEq V]
    (μ : Measure (Array 0 V C)) [IsProbabilityMeasure μ] :
    ∃ M : SubsetArrayModel 0 C, M.infiniteSampleLaw V = μ :=
  ⟨zeroRankModelOfLaw μ, zeroRankModelOfLaw_infiniteSampleLaw μ⟩

end Model

end SingletonTransfer.Structure.ExchangeableArray
