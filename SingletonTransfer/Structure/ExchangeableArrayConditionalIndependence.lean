module

public import SingletonTransfer.Structure.ExchangeableArrayLayers
public import SingletonTransfer.Structure.ConditionalIndependenceFromComplements

/-!
# Actual conditional independence of the top layer

For an exchangeable finite measure, the full-rank coordinates on a main
vertex set are conditionally independent given all lower and auxiliary
coordinates, provided an infinite disjoint auxiliary vertex set is available.
The single-coordinate identities are supplied by the proved permutation
locality theorem, rather than assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory ArrayCoordinateInformation

variable {k : ℕ} {V C : Type*} [DecidableEq V] [MeasurableSpace C]

abbrev topCoordinateInfo {M : Set V} (e : topFaces k M) :
    MeasurableSpace (Array k V C) :=
  MeasurableSpace.comap (fun x : Array k V C => x e.val) inferInstance

abbrev topComplementInfo {M : Set V} (e : topFaces k M) :
    MeasurableSpace (Array k V C) :=
  coordinateComplementSigma (baseInfo k M) (topCoordinateInfo (C := C)) e

omit [DecidableEq V] in
theorem topComplementInfo_le_otherInfo {M : Set V} (e : topFaces k M) :
    topComplementInfo (C := C) e ≤ otherInfo (C := C) e.val := by
  apply sup_le (baseInfo_le_otherInfo e.val e.property)
  apply iSup_le
  intro f
  apply iSup_le
  intro hfe
  apply (measurable_coordinate (id : Array k V C → Array k V C) (others e.val) ?_).comap_le
  intro h
  exact hfe (Subtype.ext h)

/-- No additional top-coordinate information changes the conditional law
of a top coordinate once the actual lower/auxiliary base is known. -/
theorem conditionalExpectation_top_complement
    {μ : Measure (Array k V C)} [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    {M A : Set V} (hA : A.Infinite) (hMA : Disjoint M A)
    (e : topFaces k M) (φ : C → ℝ)
    (hf : MemLp (fun x : Array k V C => φ (x e.val)) 2 μ) :
    μ[(fun x => φ (x e.val)) | topComplementInfo e] =ᵐ[μ]
      μ[(fun x => φ (x e.val)) | baseInfo k M] := by
  have hBase := conditionalExpectation_top_given_other hμ hA hMA e.val e.property φ hf
  have hComp := conditionalExpectation_intermediate hμ e.val A hA (topComplementInfo e)
    ((localInfo_le_baseInfo hMA e.val e.property).trans le_sup_left)
    (topComplementInfo_le_otherInfo e) φ hf
  exact hComp.symm.trans hBase

/-- The actual top coordinates are conditionally independent in mathlib's
standard definition. No conditional independence is an input here. -/
theorem top_coordinates_conditionally_independent
    [StandardBorelSpace (Array k V C)]
    {μ : Measure (Array k V C)} [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    {M A : Set V} (hA : A.Infinite) (hMA : Disjoint M A) :
    ProbabilityTheory.iCondIndepFun (baseInfo k M)
      (sigma_le (id : Array k V C → Array k V C) measurable_id (baseFaces k M))
      (fun e : topFaces k M => fun x : Array k V C => x e.val) μ := by
  apply iCondIndepFun_of_complement_conditioning (baseInfo k M)
    (sigma_le (id : Array k V C → Array k V C) measurable_id (baseFaces k M))
    (fun e : topFaces k M => fun x : Array k V C => x e.val)
    (fun e => measurable_pi_apply e.val)
  intro e s hs
  classical
  have hi : MemLp (((fun x : Array k V C => x e.val) ⁻¹' s).indicator
      (fun _ => (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator (hs.preimage (measurable_pi_apply e.val))
  have heq : (fun x : Array k V C => s.indicator (fun _ : C => (1 : ℝ)) (x e.val)) =
      ((fun x : Array k V C => x e.val) ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    funext x
    rfl
  have h := conditionalExpectation_top_complement hμ hA hMA e
    (s.indicator (fun _ : C => (1 : ℝ))) (by rw [heq]; exact hi)
  simpa only [heq] using h

end SingletonTransfer.Structure.ExchangeableArray
