module

public import Mathlib.MeasureTheory.Constructions.ProjectiveFamilyContent
public import Mathlib.MeasureTheory.OuterMeasure.OfAddContent
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Clopen

/-!
# Actual projective limits for finite coordinate spaces

A consistent family of finite-coordinate probability laws has a genuine
probability measure on the full product.  The proof equips each finite
coordinate space with the discrete topology.  Cylinders are then clopen
and compact, so every cylinder cover has a finite subcover.  Finite
additivity of the projective content therefore implies sigma-subadditivity,
and the Caratheodory construction produces the desired measure.

No exchangeable-array representation theorem is assumed here.  In
particular, a projective limit law is not yet an independent-subset-coordinate
hypergraphon representation.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory Set
open scoped ENNReal

variable {ι : Type*} {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
  [∀ i, Finite (α i)]
  {P : ∀ J : Finset ι, Measure (∀ j : J, α j)}

/-- Finite-coordinate projective content is sigma-subadditive, by compactness
of the product of the discrete coordinate spaces. -/
theorem finiteProjectiveContent_sigmaSubadditive
    (hP : IsProjectiveMeasureFamily P) :
    (projectiveFamilyContent hP).IsSigmaSubadditive := by
  let _ : ∀ i, TopologicalSpace (α i) := fun _ => ⊥
  let _ : ∀ i, DiscreteTopology (α i) := fun _ => ⟨rfl⟩
  have hclopen (s : Set (∀ i, α i)) (hs : s ∈ measurableCylinders α) :
      IsClopen s := by
    obtain ⟨J, S, _hS, rfl⟩ := (mem_measurableCylinders _).mp hs
    exact (isClopen_discrete S).preimage J.continuous_restrict
  intro f hf hUnion
  have hcompact : IsCompact (⋃ n, f n) := (hclopen _ hUnion).isClosed.isCompact
  obtain ⟨J, hJ⟩ := hcompact.elim_finite_subcover f
    (fun n => (hclopen _ (hf n)).isOpen) Subset.rfl
  have hcover : (⋃ n, f n) = ⋃ n ∈ J, f n := by
    apply Subset.antisymm hJ
    exact iUnion₂_subset fun n _ => subset_iUnion f n
  calc
    projectiveFamilyContent hP (⋃ n, f n) =
        projectiveFamilyContent hP (⋃ n ∈ J, f n) := congrArg _ hcover
    _ ≤ ∑ n ∈ J, projectiveFamilyContent hP (f n) :=
      addContent_biUnion_le isSetRing_measurableCylinders (fun n _ => hf n)
    _ ≤ ∑' n, projectiveFamilyContent hP (f n) := ENNReal.sum_le_tsum J

/-- The actual measure extending a consistent family of finite-state laws. -/
def finiteProjectiveLimit (hP : IsProjectiveMeasureFamily P) :
    Measure (∀ i, α i) :=
  (projectiveFamilyContent hP).measure isSetSemiring_measurableCylinders
    generateFrom_measurableCylinders.symm.le
    (finiteProjectiveContent_sigmaSubadditive hP)

/-- The constructed measure has exactly the specified cylinder probabilities. -/
theorem finiteProjectiveLimit_cylinder (hP : IsProjectiveMeasureFamily P)
    (J : Finset ι) {S : Set (∀ j : J, α j)} (hS : MeasurableSet S) :
    finiteProjectiveLimit hP (cylinder J S) = P J S := by
  rw [finiteProjectiveLimit,
    AddContent.measure_eq _ _ generateFrom_measurableCylinders.symm _
      ((mem_measurableCylinders _).mpr ⟨J, S, hS, rfl⟩),
    projectiveFamilyContent_cylinder hP hS]

/-- The full-product measure projects to each original finite law. -/
theorem finiteProjectiveLimit_isProjectiveLimit (hP : IsProjectiveMeasureFamily P) :
    IsProjectiveLimit (finiteProjectiveLimit hP) P := by
  intro J
  apply Measure.ext
  intro S hS
  have hm : Measurable (J.restrict (π := α)) :=
    .of_eval (fun _ => measurable_pi_apply _)
  rw [Measure.map_apply hm hS]
  exact finiteProjectiveLimit_cylinder hP J hS

instance finiteProjectiveLimit_probability [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    IsProbabilityMeasure (finiteProjectiveLimit hP) :=
  (finiteProjectiveLimit_isProjectiveLimit hP).isProbabilityMeasure

/-- Existence and uniqueness of the full product law for a consistent family
of finite-coordinate probability laws.  No countability of the index set is
needed for this finite-state extension. -/
theorem exists_unique_finiteProjectiveLimit [∀ J, IsProbabilityMeasure (P J)]
    (hP : IsProjectiveMeasureFamily P) :
    ∃! μ : Measure (∀ i, α i), IsProjectiveLimit μ P := by
  refine ⟨finiteProjectiveLimit hP, finiteProjectiveLimit_isProjectiveLimit hP, ?_⟩
  intro μ hμ
  exact hμ.unique (finiteProjectiveLimit_isProjectiveLimit hP)

end SingletonTransfer.Structure
