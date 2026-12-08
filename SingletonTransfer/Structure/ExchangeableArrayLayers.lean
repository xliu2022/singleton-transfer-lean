module

public import SingletonTransfer.Structure.ExchangeableArrayLocality

/-!
# Separating the top layer from actual lower and auxiliary coordinates

The base information consists of all coordinates except full-rank faces
contained in the chosen main vertex set.  Every local auxiliary information
space around a main top face lies in this base when the auxiliary vertices
are outside the main set.  Consequently the conditional expectation of a
top coordinate, given all other coordinates, already depends on this base.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ArrayCoordinateInformation

variable {k : ℕ} {V C : Type*} [DecidableEq V] [MeasurableSpace C]

/-- Full-rank faces entirely in the main vertex set. -/
def topFaces (k : ℕ) (M : Set V) : Set (Face k V) :=
  {e | e.val.card = k ∧ (e.val : Set V) ⊆ M}

/-- Lower faces and all faces using an auxiliary vertex. -/
def baseFaces (k : ℕ) (M : Set V) : Set (Face k V) := (topFaces k M)ᶜ

abbrev baseInfo (k : ℕ) (M : Set V) : MeasurableSpace (Array k V C) :=
  sigma (id : Array k V C → Array k V C) (baseFaces k M)

omit [DecidableEq V] in
theorem localFaces_subset_baseFaces {M A : Set V} (hMA : Disjoint M A)
    (e : Face k V) (he : e ∈ topFaces k M) :
    localFaces e A ⊆ baseFaces k M := by
  intro f hf htop
  have hsub : f.val ⊆ e.val := by
    intro x hx
    rcases hf.1 hx with hxE | hxA
    · exact hxE
    · exact False.elim (Set.disjoint_left.mp hMA (htop.2 hx) hxA)
  apply hf.2
  apply Subtype.ext
  exact Finset.eq_of_subset_of_card_le hsub (by rw [he.1, htop.1])

omit [DecidableEq V] in
theorem baseFaces_subset_others {M : Set V} (e : Face k V)
    (he : e ∈ topFaces k M) : baseFaces k M ⊆ others e := by
  intro f hf hfe
  exact hf (hfe.symm ▸ he)

omit [DecidableEq V] in
theorem localInfo_le_baseInfo {M A : Set V} (hMA : Disjoint M A)
    (e : Face k V) (he : e ∈ topFaces k M) :
    localInfo (C := C) e A ≤ baseInfo (C := C) k M :=
  sigma_mono id (localFaces_subset_baseFaces hMA e he)

omit [DecidableEq V] in
theorem baseInfo_le_otherInfo {M : Set V} (e : Face k V)
    (he : e ∈ topFaces k M) : baseInfo (C := C) k M ≤ otherInfo (C := C) e :=
  sigma_mono id (baseFaces_subset_others e he)

/-- Each top coordinate has no additional conditional dependence on the
other top coordinates once the actual base information is given. -/
theorem conditionalExpectation_top_given_other
    {μ : Measure (Array k V C)} [IsFiniteMeasure μ] (hμ : IsExchangeable μ)
    {M A : Set V} (hA : A.Infinite) (hMA : Disjoint M A)
    (e : Face k V) (he : e ∈ topFaces k M)
    (φ : C → ℝ) (hf : MemLp (fun x : Array k V C => φ (x e)) 2 μ) :
    μ[(fun x => φ (x e)) | otherInfo e] =ᵐ[μ]
      μ[(fun x => φ (x e)) | baseInfo k M] :=
  conditionalExpectation_intermediate hμ e A hA (baseInfo k M)
    (localInfo_le_baseInfo hMA e he) (baseInfo_le_otherInfo e he) φ hf

end SingletonTransfer.Structure.ExchangeableArray
