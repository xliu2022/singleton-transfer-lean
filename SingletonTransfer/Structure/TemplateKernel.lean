module

public import SingletonTransfer.Structure.FiniteTemplates
public import SingletonTransfer.Structure.SamplingKernelRestriction
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Finite weighted templates as actual hypergraphons

The vertex space consists of the original template classes with their strictly
positive atomic probabilities. All higher subset coordinates are present but
ignored by the zero-one template rule. This gives exactly the template's
weighted homomorphism profile, including repeated class indices.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.FiniteWeightedTemplate

open MeasureTheory Hypergraphon Palette WeightedKernel
open scoped BigOperators ENNReal unitInterval

attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def measure (T : FiniteWeightedTemplate k) : Measure (Fin T.classCount) :=
  ∑ i, ENNReal.ofReal (T.weight i) • Measure.dirac i

instance measure_finite (T : FiniteWeightedTemplate k) : IsFiniteMeasure T.measure := by
  constructor
  simp only [measure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  exact ENNReal.sum_lt_top.mpr (fun _ _ => ENNReal.ofReal_lt_top)

instance measure_probability (T : FiniteWeightedTemplate k) : IsProbabilityMeasure T.measure := by
  constructor
  simp only [measure, Measure.finsetSum_apply, Measure.smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (T.positive i).le), T.sum_one, ENNReal.ofReal_one]

theorem measure_singleton (T : FiniteWeightedTemplate k) (i : Fin T.classCount) :
    T.measure {i} = ENNReal.ofReal (T.weight i) := by
  rw [measure, ← Measure.sum_fintype, Measure.sum_smul_dirac_singleton]

theorem measure_singleton_pos (T : FiniteWeightedTemplate k) (i : Fin T.classCount) :
    0 < T.measure {i} := by
  rw [measure_singleton]
  exact ENNReal.ofReal_pos.mpr (T.positive i)

theorem integral_pi_measure (T : FiniteWeightedTemplate k) (f : (V → Fin T.classCount) → ℝ) :
    (∫ x, f x ∂Measure.pi (fun _ : V => T.measure)) =
      ∑ x, (∏ v, T.weight (x v)) * f x := by
  rw [integral_fintype Integrable.of_finite]
  apply Finset.sum_congr rfl
  intro x _
  simp only [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod, measure_singleton,
    ENNReal.toReal_ofReal (T.positive _).le, smul_eq_mul]

def kernel (T : FiniteWeightedTemplate k) : Hypergraphon k (Fin T.classCount) where
  value x := if x.1 ∈ T.palette.tuples then 1 else 0
  measurable_value := measurable_const.ite
    (measurable_fst (MeasurableSet.of_discrete (s := {f | f ∈ T.palette.tuples}))) measurable_const
  nonneg x := by split_ifs <;> norm_num
  le_one x := by split_ifs <;> norm_num
  symmetric perm x := by
    change (if x.1 ∘ perm ∈ T.palette.tuples then (1 : ℝ) else 0) = _
    simp only [T.symmetric.mem_comp_iff]

theorem homFunctions_iff_edges (T : FiniteWeightedTemplate k) (A : KGraph k V)
    (f : V → Fin T.classCount) :
    f ∈ homFunctions A.toPalette T.palette ↔
      ∀ e : A.edges, f ∘ edgeEmbedding ⟨e.val, A.uniform e.val e.property⟩ ∈ T.palette.tuples := by
  rw [mem_homFunctions]
  constructor
  · intro h e
    apply h
    rw [KGraph.mem_toPalette, tupleEdge_edgeEmbedding]
    exact e.property
  · intro h t ht
    let e : A.edges := ⟨KGraph.tupleEdge t, KGraph.mem_toPalette.mp ht⟩
    let ee : EdgeSet k V := ⟨e.val, A.uniform e.val e.property⟩
    have he : KGraph.tupleEdge (edgeEmbedding ee) = KGraph.tupleEdge t := tupleEdge_edgeEmbedding ee
    obtain ⟨perm, hperm⟩ := KGraph.exists_perm_of_tupleEdge_eq (edgeEmbedding ee).injective he
    rw [← hperm, ← Function.comp_assoc]
    exact T.symmetric perm (f ∘ edgeEmbedding ee) (h e)

theorem kernel_homIntegrand (T : FiniteWeightedTemplate k) (A : KGraph k V)
    (x : Coordinates k V (Fin T.classCount)) :
    T.kernel.homIntegrand A x =
      if x.1 ∈ homFunctions A.toPalette T.palette then 1 else 0 := by
  change (∏ e : A.edges,
    if x.1 ∘ edgeEmbedding ⟨e.val, A.uniform e.val e.property⟩ ∈ T.palette.tuples
      then (1 : ℝ) else 0) = _
  by_cases h : x.1 ∈ homFunctions A.toPalette T.palette
  · rw [ite_eq_left h]
    exact Finset.prod_eq_one fun e _ => ite_eq_left ((T.homFunctions_iff_edges A x.1).mp h e)
  · rw [ite_eq_right h]
    have hn : ¬∀ e : A.edges,
      x.1 ∘ edgeEmbedding ⟨e.val, A.uniform e.val e.property⟩ ∈ T.palette.tuples :=
      fun he => h ((T.homFunctions_iff_edges A x.1).mpr he)
    obtain ⟨e, he⟩ := not_forall.mp hn
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

/-- The kernel representation has exactly the weighted template homomorphism densities. -/
theorem kernel_homDensity (T : FiniteWeightedTemplate k) (A : KGraph k V) :
    T.kernel.homDensity T.measure A = Palette.homDensity A.toPalette T.palette T.weight := by
  unfold Hypergraphon.homDensity
  simp_rw [T.kernel_homIntegrand A]
  change (∫ x, (if x.1 ∈ homFunctions A.toPalette T.palette then (1 : ℝ) else 0)
    ∂(Measure.pi (fun _ : V => T.measure)).prod
      (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))) = _
  have hfst := integral_fun_fst (μ := Measure.pi (fun _ : V => T.measure))
    (ν := Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))
    (fun f : V → Fin T.classCount => if f ∈ homFunctions A.toPalette T.palette then (1 : ℝ) else 0)
  rw [probReal_univ, one_smul] at hfst
  refine hfst.trans ?_
  rw [T.integral_pi_measure]
  rw [homDensity_eq_mean]
  simp only [mean, piWeight, WeightedKernel.indicator]
  congr 2
  · exact Subsingleton.elim _ _
  · funext x
    congr 2

theorem kernel_homDensity_profile (T : FiniteWeightedTemplate k) (A : FiniteGraph k) :
    T.kernel.homDensity T.measure A.2 = (T.profile A : ℝ) := T.kernel_homDensity A.2

end SingletonTransfer.Structure.FiniteWeightedTemplate
