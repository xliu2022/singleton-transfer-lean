module

public import SingletonTransfer.Structure.ExchangeableArrayRankZero
public import SingletonTransfer.Structure.ExchangeableArrayReconstruction
public import SingletonTransfer.Structure.ExchangeableArrayTopSampling
public import SingletonTransfer.Structure.SubsetArrayModelLift
public import SingletonTransfer.Structure.ExchangeableArrayEmbedding
public import Mathlib.Logic.Equiv.Nat

/-!
# Actual subset-coordinate representation of exchangeable arrays

Every probability law of a finite-rank, common-color exchangeable array
on the natural numbers has an actual symmetric measurable model driven
by independent uniform subset coordinates.  The proof is by rank induction.

At the successor step, split the vertices into two infinite copies,
internalize all auxiliary coordinates in lower-rank colors, apply the
induction hypothesis to that actual lower array law, and adjoin the actual
symmetric top sampler.  The uniform rank split and the proved full joint
sampling law give the entire reconstructed distribution.  Exchangeability
then identifies the main restriction with the original law.

The representation is a conclusion, not a premise.  The empty subset
coordinate is retained, so this statement also covers nondissociated
exchangeable laws.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory Function
open scoped unitInterval

variable {k : ℕ} {C : Type*}

/-- The anchored top coordinates are precisely the top restriction of
the actual main array. -/
theorem mainTopColors_eq_topRank_relabel
    (x : Array (k + 1) (ℕ ⊕ ℕ) C) :
    mainTopColors x = topRank (relabel (Embedding.inl : ℕ ↪ ℕ ⊕ ℕ) x) := by
  funext e
  rw [mainTopColors_apply]
  apply congrArg x
  apply Subtype.ext
  rw [mainTopFaceEmbedding_val]
  change e.val.disjSum (∅ : Finset ℕ) = e.val.image Sum.inl
  rw [Finset.disjSum_empty, Finset.map_eq_image]
  rfl

section Successor

variable [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  (μ : Measure (Array (k + 1) (ℕ ⊕ ℕ) C)) [IsFiniteMeasure μ]

/-- A concrete successor model, using the actual symmetric conditional
sampler and the empty-auxiliary output of the lower color. -/
def internalizedModelLift (c0 : C) (M : SubsetArrayModel k (Finset ℕ → C)) :
    SubsetArrayModel (k + 1) C :=
  M.lift (fun y => y ∅) (measurable_pi_apply ∅)
    (symmetricAnchorSampler μ c0) (measurable_symmetricAnchorSampler μ c0)
    (symmetricAnchorSampler_invariant μ c0)

/-- The concrete lift assembles exactly the lower colors and the common
top sampler used by the actual joint-law theorem. -/
theorem assembleLift_eq_reconstructMain (c0 : C) :
    SubsetArrayModel.assembleLift (V := ℕ) (fun y : Finset ℕ → C => y ∅)
      (symmetricAnchorSampler μ c0) =
        reconstructMain ∘ fun p => (p.1, sampleMainTops μ c0 p) := rfl

/-- An actual model for the internalized lower law gives an actual model
for the full main array law.  The sole law-matching premise concerns the
already constructed lower model and is discharged by rank induction below. -/
theorem infiniteSampleLaw_internalizedModelLift
    (hμ : IsExchangeable μ) (c0 : C) (M : SubsetArrayModel k (Finset ℕ → C))
    (hM : M.infiniteSampleLaw ℕ = μ.map (internalize c0)) :
    (internalizedModelLift μ c0 M).infiniteSampleLaw ℕ =
      μ.map (relabel (Embedding.inl : ℕ ↪ ℕ ⊕ ℕ)) := by
  have hjoint :
      ((μ.map (internalize c0)).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) ℕ => (volume : Measure I)))).map
          (fun p => (p.1, sampleMainTops μ c0 p)) =
        μ.map (fun x => (internalize c0 x, mainTopColors x)) := by
    simpa only [id_eq] using
      (jointSampleMainTops_map_of_baseModel μ hμ c0
        (μ.map (internalize c0)) id measurable_id Measure.map_id)
  calc
    _ = ((M.infiniteSampleLaw ℕ).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) ℕ => (volume : Measure I)))).map
          (SubsetArrayModel.assembleLift (fun y : Finset ℕ → C => y ∅)
            (symmetricAnchorSampler μ c0)) :=
      M.infiniteSampleLaw_lift (fun y => y ∅) (measurable_pi_apply ∅)
        (symmetricAnchorSampler μ c0) (measurable_symmetricAnchorSampler μ c0)
        (symmetricAnchorSampler_invariant μ c0)
    _ = ((μ.map (internalize c0)).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) ℕ => (volume : Measure I)))).map
          (SubsetArrayModel.assembleLift (fun y : Finset ℕ → C => y ∅)
            (symmetricAnchorSampler μ c0)) := by rw [hM]
    _ = (((μ.map (internalize c0)).prod
        (Measure.infinitePi (fun _ : TopFace (k + 1) ℕ => (volume : Measure I)))).map
          (fun p => (p.1, sampleMainTops μ c0 p))).map reconstructMain := by
      rw [Measure.map_map measurable_reconstructMain (measurable_jointSampleMainTops μ c0)]
      rfl
    _ = (μ.map (fun x => (internalize c0 x, mainTopColors x))).map reconstructMain := by
      rw [hjoint]
    _ = _ := by
      simp_rw [mainTopColors_eq_topRank_relabel]
      exact map_reconstructMain_internalize μ c0

end Successor

/-- Every actual exchangeable probability law of a finite-rank common-color
array on the natural numbers is generated by an actual symmetric measurable
subset-coordinate model.  No representation or conditional-independence
assumption is present. -/
theorem exists_subsetArrayModel [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
    (μ : Measure (Array k ℕ C)) [IsProbabilityMeasure μ] (hμ : IsExchangeable μ) :
    ∃ M : SubsetArrayModel k C, M.infiniteSampleLaw ℕ = μ := by
  induction k generalizing C with
  | zero => exact exists_rankZeroModel μ
  | succ k ih =>
      let ν : Measure (Array (k + 1) (ℕ ⊕ ℕ) C) :=
        μ.map (relabel Equiv.natSumNatEquivNat.toEmbedding)
      have : IsProbabilityMeasure ν := by dsimp [ν]; infer_instance
      have hν : IsExchangeable ν := hμ.map_relabel_equiv Equiv.natSumNatEquivNat
      let c0 : C := Classical.choice (inferInstance : Nonempty C)
      have hlower : IsExchangeable (ν.map (internalize c0)) := hν.map_internalize c0
      obtain ⟨M, hM⟩ := ih (C := Finset ℕ → C) (ν.map (internalize c0)) hlower
      refine ⟨internalizedModelLift ν c0 M, ?_⟩
      rw [infiniteSampleLaw_internalizedModelLift ν hν c0 M hM]
      exact hμ.map_relabel_equiv_restrict Equiv.natSumNatEquivNat Embedding.inl

end SingletonTransfer.Structure.ExchangeableArray
