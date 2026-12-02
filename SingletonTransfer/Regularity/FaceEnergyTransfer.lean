module

public import SingletonTransfer.Regularity.EnergyTransfer
public import SingletonTransfer.Regularity.SimultaneousFaceRegularity

/-!
# Actual polyad density transfer under a small energy gap

The exceptional sets consist of crossing vertex assignments whose actual
coarse and fine polyad edge densities differ. Their normalized cardinalities
are bounded first on each constituent and then simultaneously by the summed
profile-energy gap. Empty polyad cells require no separate assumptions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Actual assignments at which the two polyad densities differ by at least `η`. -/
def densityChangeSet (P Q : FacePartition k I V) (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (η : ℝ) : Finset (LocalVertices V e.val) :=
  Finset.univ.filter fun a =>
    η ≤ |relativeDensity E (Q.cell e (Q.profile e a)) -
      relativeDensity E (P.cell e (P.profile e a))|

@[simp] theorem mem_densityChangeSet (P Q : FacePartition k I V) (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (η : ℝ) (a : LocalVertices V e.val) :
    a ∈ densityChangeSet P Q e E η ↔
      η ≤ |relativeDensity E (Q.cell e (Q.profile e a)) -
        relativeDensity E (P.cell e (P.profile e a))| := by
  simp only [densityChangeSet, Finset.mem_filter, Finset.mem_univ, true_and]

variable [∀ i, Nonempty (V i)]

/-- The generic conditional average is exactly the actual polyad edge density. -/
theorem conditionalAverage_profile_eq_density (P : FacePartition k I V)
    (e : Face k I) (E : Finset (LocalVertices V e.val)) (a : LocalVertices V e.val) :
    conditionalAverage (uniformWeight (LocalVertices V e.val)) (P.profile e)
      (indicator E) a = relativeDensity E (P.cell e (P.profile e a)) := by
  rw [conditionalAverage, cellAverage_uniform_indicator, labelCell_profile]

/-- The weighted large-change event and the actual density-change set coincide. -/
theorem largeAverageChange_profile_eq (P Q : FacePartition k I V) (e : Face k I)
    (E : Finset (LocalVertices V e.val)) (η : ℝ) :
    largeAverageChange (uniformWeight (LocalVertices V e.val))
      (P.profile e) (Q.profile e) (indicator E) η = densityChangeSet P Q e E η := by
  ext a
  simp only [mem_largeAverageChange, mem_densityChangeSet,
    conditionalAverage_profile_eq_density]

/-- The exact actual exceptional fraction times `η²` is bounded by the
constituent energy increase, including `η = 0`. -/
theorem Refines.densityChange_fraction_mul_sq_le {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val))
    {η : ℝ} (hη : 0 ≤ η) :
    ((densityChangeSet P Q e E η).card : ℝ) /
        Fintype.card (LocalVertices V e.val) * η ^ 2 ≤
      Q.profileEnergy e E - P.profileEnergy e E := by
  rw [← mass_uniform, ← largeAverageChange_profile_eq]
  exact largeAverageChange_mass_mul_sq_le isProbabilityWeight_uniformWeight.1
    (P.profile e) (Q.profile e) (indicator E) (hQP.profile_factors e) hη

/-- Actual exceptional assignment counts from an explicit constituent energy budget. -/
theorem Refines.densityChange_fraction_le_of_gap {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val))
    {η ε : ℝ} (hη : 0 < η)
    (hgap : Q.profileEnergy e E - P.profileEnergy e E ≤ ε * η ^ 2) :
    ((densityChangeSet P Q e E η).card : ℝ) /
      Fintype.card (LocalVertices V e.val) ≤ ε := by
  have h := (hQP.densityChange_fraction_mul_sq_le e E hη.le).trans hgap
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp (by simpa only [mul_comm] using h)

/-- A small energy gap also controls the average absolute change of actual
polyad densities, with no lower bound on individual cell sizes. -/
theorem Refines.mean_abs_density_change_sq_le {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (e : Face k I) (E : Finset (LocalVertices V e.val)) :
    (mean (uniformWeight (LocalVertices V e.val)) fun a =>
      |relativeDensity E (Q.cell e (Q.profile e a)) -
        relativeDensity E (P.cell e (P.profile e a))|) ^ 2 ≤
      Q.profileEnergy e E - P.profileEnergy e E := by
  have h := mean_abs_average_change_sq_le isProbabilityWeight_uniformWeight
    (P.profile e) (Q.profile e) (indicator E) (hQP.profile_factors e)
  simpa only [conditionalAverage_profile_eq_density, profileEnergy] using h

variable [Fintype I]

/-- Every constituent energy gap is at most their actual sum. -/
theorem Refines.profileEnergy_gap_le_total {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (e : Face k I) :
    Q.profileEnergy e (E e) - P.profileEnergy e (E e) ≤
      Q.totalEnergy E - P.totalEnergy E := by
  have h := hQP.totalEnergy_increment E e
    (a := Q.profileEnergy e (E e) - P.profileEnergy e (E e))
    (by change P.profileEnergy e (E e) + _ ≤ Q.profileEnergy e (E e); linarith)
  linarith

/-- Summed exceptional fractions are controlled by the same total-energy gap;
there is no extra factor equal to the number of constituents. -/
theorem Refines.sum_densityChange_fraction_mul_sq_le {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    {η : ℝ} (hη : 0 ≤ η) :
    (∑ e : Face k I, ((densityChangeSet P Q e (E e) η).card : ℝ) /
      Fintype.card (LocalVertices V e.val)) * η ^ 2 ≤
      Q.totalEnergy E - P.totalEnergy E := by
  rw [Finset.sum_mul]
  calc
    _ ≤ ∑ e : Face k I, (Q.profileEnergy e (E e) - P.profileEnergy e (E e)) :=
      Finset.sum_le_sum (fun e _ => hQP.densityChange_fraction_mul_sq_le e (E e) hη)
    _ = _ := by simp only [totalEnergy, profileEnergy, Finset.sum_sub_distrib]

/-- A prescribed total energy budget bounds the sum of actual normalized
exceptional counts by `ε`. -/
theorem Refines.sum_densityChange_fraction_le_of_gap {P Q : FacePartition k I V}
    (hQP : Q.Refines P) (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    {η ε : ℝ} (hη : 0 < η)
    (hgap : Q.totalEnergy E - P.totalEnergy E ≤ ε * η ^ 2) :
    (∑ e : Face k I, ((densityChangeSet P Q e (E e) η).card : ℝ) /
      Fintype.card (LocalVertices V e.val)) ≤ ε := by
  have h := (hQP.sum_densityChange_fraction_mul_sq_le E hη.le).trans hgap
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp (by simpa only [mul_comm] using h)

end SingletonTransfer.Regularity.FacePartition
