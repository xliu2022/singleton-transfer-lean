module

public import SingletonTransfer.Structure.ExchangeableArrayAnchors
public import SingletonTransfer.Structure.ExchangeableArrayConditionalKernels
public import Mathlib.Data.Finset.Preimage

/-!
# The common anchored kernel is the genuine localized top kernel

The finite lower-face index set of an anchor is explicitly identified with
the lower main faces inside its actual image. The inverse takes the finite
preimage under the anchor embedding. This gives an actual measurable
equivalence of observation spaces and exact equality of their information.

For an exchangeable law with infinitely many auxiliary vertices, conditioning
a top color on the whole internalized lower array consequently gives the
single canonical anchored kernel, pulled back by the anchor restriction.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory Function

variable {k : ℕ} {A C : Type*}

/-- Map a finite lower face into the actual main-vertex image of its anchor. -/
def anchorLowerFace (f : Fin (k + 1) ↪ ℕ) (a : Face k (Fin (k + 1))) :
    localLowerFaces (anchorFace (A := A) f) :=
  ⟨mapFace f a, by
    intro n hn
    rw [anchorFace_toLeft]
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hn
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩

/-- The inverse lower face is the genuine finite preimage of its vertex set. -/
def anchorLowerPreimage (f : Fin (k + 1) ↪ ℕ)
    (a : localLowerFaces (anchorFace (A := A) f)) : Face k (Fin (k + 1)) :=
  ⟨a.val.val.preimage f f.injective.injOn, by
    classical
    rw [Finset.card_preimage]
    exact (Finset.card_filter_le _ _).trans a.val.property⟩

/-- Actual equivalence of all proper main faces in the finite anchor and its image. -/
def anchorLowerEquiv (f : Fin (k + 1) ↪ ℕ) :
    Face k (Fin (k + 1)) ≃ localLowerFaces (anchorFace (A := A) f) where
  toFun := anchorLowerFace f
  invFun := anchorLowerPreimage f
  left_inv a := by
    apply Subtype.ext
    change (a.val.image f).preimage f f.injective.injOn = a.val
    rw [← Finset.map_eq_image, Finset.preimage_map]
  right_inv a := by
    apply Subtype.ext
    apply Subtype.ext
    change (a.val.val.preimage f f.injective.injOn).image f = a.val.val
    ext n
    constructor
    · intro hn
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hn
      exact Finset.mem_preimage.mp hi
    · intro hn
      have hr := a.property hn
      rw [anchorFace_toLeft] at hr
      obtain ⟨i, _, rfl⟩ := Finset.mem_map.mp hr
      exact Finset.mem_image.mpr ⟨i, Finset.mem_preimage.mpr hn, rfl⟩

@[simp] theorem anchorLowerEquiv_val (f : Fin (k + 1) ↪ ℕ)
    (a : Face k (Fin (k + 1))) : (anchorLowerEquiv (A := A) f a).val = mapFace f a := rfl

@[simp] theorem anchorLowerEquiv_symm_val (f : Fin (k + 1) ↪ ℕ)
    (a : localLowerFaces (anchorFace (A := A) f)) :
    ((anchorLowerEquiv f).symm a).val = a.val.val.preimage f f.injective.injOn := rfl

section Information

variable [MeasurableSpace C]

/-- Relabel the actual local observation by the fixed finite anchor indices. -/
def anchorObservationEquiv (f : Fin (k + 1) ↪ ℕ) :
    (localLowerFaces (anchorFace (A := A) f) → Finset A → C) ≃ᵐ
      Array k (Fin (k + 1)) (Finset A → C) where
  toFun y a := y (anchorLowerEquiv f a)
  invFun z a := z ((anchorLowerEquiv f).symm a)
  left_inv y := by funext a; simp
  right_inv z := by funext a; simp
  measurable_toFun := .of_eval fun a => measurable_pi_apply (anchorLowerEquiv f a)
  measurable_invFun := .of_eval fun a => measurable_pi_apply ((anchorLowerEquiv f).symm a)

theorem anchorObservation_eq_local (c0 : C) (f : Fin (k + 1) ↪ ℕ) :
    anchorObservation (A := A) c0 f =
      anchorObservationEquiv f ∘ localInternalize c0 (anchorFace f) := rfl

theorem anchorObservationEquiv_restriction (f : Fin (k + 1) ↪ ℕ)
    (y : Array k ℕ (Finset A → C)) :
    anchorObservationEquiv f (internalizedRestriction (anchorFace f) y) = relabel f y := rfl

/-- The anchored observation carries exactly the genuine local auxiliary information. -/
theorem anchorObservation_comap_eq_localInfo (c0 : C) (f : Fin (k + 1) ↪ ℕ) :
    MeasurableSpace.comap (anchorObservation (A := A) c0 f) MeasurableSpace.pi =
      localInfo (C := C) (anchorFace f) (Set.range Sum.inr) := by
  rw [anchorObservation_eq_local, ← MeasurableSpace.comap_comp,
    (anchorObservationEquiv (C := C) f).measurableEmbedding.comap_eq,
    localInternalize_comap_eq_localInfo c0 (anchorFace f) (anchorFace_isMainTopFace f)]

end Information

section Kernels

variable [DecidableEq A] [Infinite A] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  (μ : Measure (Array (k + 1) (ℕ ⊕ A) C)) [IsFiniteMeasure μ]

omit [DecidableEq A] [Infinite A] in
/-- The actual local top kernel is the anchored kernel in the equivalent local coordinates. -/
theorem anchorKernel_local_reindex (c0 : C) (f : Fin (k + 1) ↪ ℕ) :
    (fun z => anchorKernel μ c0 f (anchorObservationEquiv f z)) =ᵐ[
      μ.map (localInternalize c0 (anchorFace f))] localTopKernel μ c0 (anchorFace f) :=
  condDistrib_conditioning_reindex (μ := μ) (anchorColor f)
    (localInternalize c0 (anchorFace f)) (measurable_anchorColor f)
    (measurable_localInternalize c0 (anchorFace f)) (anchorObservationEquiv f)

/-- Conditioning an actual anchored top color on the complete lower array
uses the actual anchored kernel restricted to its finite lower faces. -/
theorem anchor_condDistrib_localized (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) :
    condDistrib (anchorColor f) (internalize c0) μ =ᵐ[μ.map (internalize c0)]
      (anchorKernel μ c0 f).comap (relabel f) (measurable_relabel f) := by
  have hlocal := anchorKernel_local_reindex μ c0 f
  rw [localInternalize_eq_restriction_comp c0 (anchorFace f),
    ← Measure.map_map (measurable_internalizedRestriction (anchorFace f))
      (measurable_internalize c0)] at hlocal
  have hpull : (fun y => anchorKernel μ c0 f (relabel f y)) =ᵐ[μ.map (internalize c0)]
      localizedTopKernel μ c0 (anchorFace f) :=
    ae_of_ae_map (measurable_internalizedRestriction (anchorFace f)).aemeasurable hlocal
  exact (top_condDistrib_localized μ hμ c0 (anchorFace f)
    (anchorFace_isMainTopFace f)).trans hpull.symm

/-- Every anchored top face uses the same canonical kernel, with only the
actual finite input restriction depending on its vertex embedding. -/
theorem anchor_condDistrib_canonical (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) :
    condDistrib (anchorColor f) (internalize c0) μ =ᵐ[μ.map (internalize c0)]
      (canonicalAnchorKernel μ c0).comap (relabel f) (measurable_relabel f) := by
  simpa only [anchorKernel_eq_canonical μ hμ c0 f] using
    anchor_condDistrib_localized μ hμ c0 f

end Kernels

end SingletonTransfer.Structure.ExchangeableArray
