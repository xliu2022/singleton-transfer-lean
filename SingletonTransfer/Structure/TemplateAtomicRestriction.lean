module

public import SingletonTransfer.Structure.TemplateKernel
public import SingletonTransfer.Structure.TemplateJoinLimits
public import SingletonTransfer.Palette.OptimalSupport
public import SingletonTransfer.Structure.HypergraphonJoinHomFormula

/-!
# Every finite atomic restriction is again a finite weighted template

Zero-mass colors are removed from the actual probability support. The
resulting finite template has strictly positive weights and exactly the
original shared-coordinate homomorphism integrals. This applies in
particular to the residual restriction in the measurable classification.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open Palette WeightedKernel MeasureTheory Hypergraphon
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} [Fintype V]

def ofFinite (P : Palette k V) (hP : P.Symmetric) (x : V → ℝ)
    (hx : ∀ v, 0 < x v) (hs : ∑ v, x v = 1) : FiniteWeightedTemplate k where
  classCount := Fintype.card V
  palette := P.clone (Fintype.equivFin V).symm
  symmetric := hP.clone (Fintype.equivFin V).symm
  weight := x ∘ (Fintype.equivFin V).symm
  positive _ := hx _
  sum_one := ((Fintype.equivFin V).symm.sum_comp x).trans hs

theorem ofFinite_homDensity (P : Palette k V) (hP : P.Symmetric) (x : V → ℝ)
    (hx : ∀ v, 0 < x v) (hs : ∑ v, x v = 1)
    {U : Type v} [Fintype U] (A : Palette k U) :
    homDensity A (ofFinite P hP x hx hs).palette (ofFinite P hP x hx hs).weight =
      homDensity A P x := by
  change homDensity A (P.clone (Fintype.equivFin V).symm)
    (x ∘ (Fintype.equivFin V).symm) = _
  rw [homDensity_clone]
  congr 1
  funext v
  have he := pushWeight_equiv_apply (Fintype.equivFin V).symm
    (x ∘ (Fintype.equivFin V).symm) (Fintype.equivFin V v)
  simpa only [Equiv.symm_apply_apply, Function.comp_apply] using he

def ofProbabilityWeight (P : Palette k V) (hP : P.Symmetric) (x : V → ℝ)
    (hx : IsProbabilityWeight x) : FiniteWeightedTemplate k :=
  ofFinite (P.clone (Subtype.val : weightSupport x → V)) (hP.clone Subtype.val)
    (fun v => x v.val) (fun v => mem_weightSupport.mp v.property)
    hx.restrictSupport.2

theorem ofProbabilityWeight_homDensity (P : Palette k V) (hP : P.Symmetric) (x : V → ℝ)
    (hx : IsProbabilityWeight x) {U : Type v} [Fintype U] (A : Palette k U) :
    homDensity A (ofProbabilityWeight P hP x hx).palette
      (ofProbabilityWeight P hP x hx).weight = homDensity A P x := by
  rw [ofProbabilityWeight, ofFinite_homDensity]
  rw [homDensity_clone, pushWeight_restrictSupport hx.1]

variable {U : Type v} [Fintype U] [DecidableEq U]

theorem singletonWeight_probability (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν] :
    IsProbabilityWeight (fun i => ν.real {i}) := by
  refine ⟨fun i => measureReal_nonneg, ?_⟩
  have hi := integral_fintype (μ := ν) (f := fun _ : Fin T.classCount => (1 : ℝ))
    (integrable_const 1)
  simpa only [integral_const, probReal_univ, one_smul, smul_eq_mul, mul_one] using hi.symm

theorem integral_pi_singletonWeight (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν]
    (f : (U → Fin T.classCount) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : U => ν)) =
      ∑ x, (∏ u, ν.real {x u}) * f x := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, smul_eq_mul]

/-- Changing the finite vertex law changes precisely the atomic color weights. -/
theorem kernel_homDensity_singletonWeight (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν] (A : KGraph k U) :
    T.kernel.homDensity ν A = homDensity A.toPalette T.palette (fun i => ν.real {i}) := by
  unfold Hypergraphon.homDensity
  simp_rw [T.kernel_homIntegrand A]
  change (∫ x, (if x.1 ∈ homFunctions A.toPalette T.palette then (1 : ℝ) else 0)
    ∂(Measure.pi (fun _ : U => ν)).prod
      (Measure.pi (fun _ : AuxFace k U => (volume : Measure I)))) = _
  have hfst := integral_fun_fst (μ := Measure.pi (fun _ : U => ν))
    (ν := Measure.pi (fun _ : AuxFace k U => (volume : Measure I)))
    (fun f : U → Fin T.classCount => if f ∈ homFunctions A.toPalette T.palette then (1 : ℝ) else 0)
  rw [probReal_univ, one_smul] at hfst
  refine hfst.trans ?_
  rw [T.integral_pi_singletonWeight, homDensity_eq_mean]
  simp only [mean, piWeight, WeightedKernel.indicator]
  congr 2
  · exact Subsingleton.elim _ _
  · funext x
    congr 2

def atomicRestriction (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν] : FiniteWeightedTemplate k :=
  ofProbabilityWeight T.palette T.symmetric (fun i => ν.real {i}) (T.singletonWeight_probability ν)

theorem atomicRestriction_homDensity (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν] (A : KGraph k U) :
    homDensity A.toPalette (T.atomicRestriction ν).palette (T.atomicRestriction ν).weight =
      T.kernel.homDensity ν A := by
  rw [atomicRestriction, ofProbabilityWeight_homDensity, T.kernel_homDensity_singletonWeight]

theorem atomicRestriction_kernel_homDensity (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν] (A : KGraph k U) :
    (T.atomicRestriction ν).kernel.homDensity (T.atomicRestriction ν).measure A =
      T.kernel.homDensity ν A :=
  ((T.atomicRestriction ν).kernel_homDensity A).trans (T.atomicRestriction_homDensity ν A)

omit [Fintype U] [DecidableEq U] in
theorem atomicRestriction_profile (T : FiniteWeightedTemplate k)
    (ν : Measure (Fin T.classCount)) [IsProbabilityMeasure ν] :
    (T.atomicRestriction ν).profile = T.kernel.homProfile ν := by
  funext A
  apply Subtype.ext
  exact T.atomicRestriction_homDensity ν A.2

end SingletonTransfer.Structure.FiniteWeightedTemplate
