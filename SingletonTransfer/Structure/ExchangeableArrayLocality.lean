module

public import SingletonTransfer.Structure.ExchangeableArrayIndices
public import SingletonTransfer.Structure.CoordinateConditionalExpectation

/-!
# Local conditional expectations of exchangeable arrays

An observation of one face, conditioned on every other face, has the same
conditional expectation when only faces in that face plus any infinite
auxiliary vertex set are observed. This is proved from actual vertex
exchangeability by constructing a finite permutation for each finite test.
No conditional-independence or representation assumption is used.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ArrayCoordinateInformation

variable {k : ℕ} {V C : Type*} [DecidableEq V] [MeasurableSpace C]

/-- The sigma-algebra of all face coordinates except the specified one. -/
abbrev otherInfo (e : Face k V) : MeasurableSpace (Array k V C) :=
  sigma (id : Array k V C → Array k V C) (others e)

/-- The actual local auxiliary information around a specified face. -/
abbrev localInfo (e : Face k V) (A : Set V) : MeasurableSpace (Array k V C) :=
  sigma (id : Array k V C → Array k V C) (localFaces e A)

omit [DecidableEq V] in
theorem localInfo_le_otherInfo (e : Face k V) (A : Set V) :
    localInfo (C := C) e A ≤ otherInfo (C := C) e :=
  sigma_mono id (localFaces_subset_others e A)

/-- Single-coordinate conditional expectation is determined by genuine
local auxiliary coordinates. This includes ordinary top-rank edges. -/
theorem conditionalExpectation_local
    {μ : Measure (Array k V C)} [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    (e : Face k V) (A : Set V) (hA : A.Infinite)
    (φ : C → ℝ) (hf : MemLp (fun x : Array k V C => φ (x e)) 2 μ) :
    μ[(fun x => φ (x e)) | otherInfo e] =ᵐ[μ]
      μ[(fun x => φ (x e)) | localInfo e A] := by
  apply condExp_coordinate_eq_of_finite_transport id measurable_id
    (localFaces e A) (others e) (localFaces_subset_others e A) hf
  intro J
  obtain ⟨g, _, _, _, he, hlocal⟩ := exists_localizingPermutation_subtype e A hA J
  refine ⟨relabel g.toEmbedding, hμ.measurePreserving_relabel g, ?_, ?_⟩
  · exact Filter.Eventually.of_forall fun x => by simp only [relabel_apply, he]
  · apply finiteSigma_comap_le id (others e) (localFaces e A) J
    intro f
    exact measurable_coordinate id (localFaces e A) (hlocal f.val f.property)

/-- Any intermediate information space containing the local coordinates
gives the same conditional expectation as all the other coordinates. -/
theorem conditionalExpectation_intermediate
    {μ : Measure (Array k V C)} [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    (e : Face k V) (A : Set V) (hA : A.Infinite)
    (B : MeasurableSpace (Array k V C))
    (hLB : localInfo e A ≤ B) (hBO : B ≤ otherInfo e)
    (φ : C → ℝ) (hf : MemLp (fun x : Array k V C => φ (x e)) 2 μ) :
    μ[(fun x => φ (x e)) | otherInfo e] =ᵐ[μ]
      μ[(fun x => φ (x e)) | B] := by
  have hO := sigma_le (m₀ := MeasurableSpace.pi)
    (id : Array k V C → Array k V C) measurable_id (others e)
  have hB := hBO.trans hO
  have hlocal := conditionalExpectation_local hμ e A hA φ hf
  have hmeas : AEStronglyMeasurable[B]
      (μ[(fun x => φ (x e)) | localInfo e A]) μ :=
    stronglyMeasurable_condExp.aestronglyMeasurable.mono hLB
  have hBL : μ[(fun x => φ (x e)) | B] =ᵐ[μ]
      μ[(fun x => φ (x e)) | localInfo e A] :=
    (condExp_condExp_of_le hBO hO).symm.trans
      ((condExp_congr_ae (m := B) hlocal).trans
        (condExp_of_aestronglyMeasurable' hB hmeas integrable_condExp))
  exact hlocal.trans hBL.symm

end SingletonTransfer.Structure.ExchangeableArray
