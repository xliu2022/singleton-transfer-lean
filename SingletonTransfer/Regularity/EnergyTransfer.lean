module

public import SingletonTransfer.Regularity.RefinementEnergy
public import SingletonTransfer.Weighted.SetSections

/-!
# Transfer through a small refinement-energy gap

A small energy increase bounds the actual mass where coarse and fine cell
averages differ. The identities and bounds retain zero-mass cells. Under a
probability weight the mean absolute change is controlled by the square root
of the energy gap, stated without introducing square roots.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w} [Fintype X]

/-- The actual points where two partition averages differ by at least `η`. -/
def largeAverageChange (μ : X → ℝ) (p : X → A) (q : X → B)
    (f : X → ℝ) (η : ℝ) : Finset X :=
  Finset.univ.filter fun x =>
    η ≤ |conditionalAverage μ q f x - conditionalAverage μ p f x|

@[simp] theorem mem_largeAverageChange (μ : X → ℝ) (p : X → A)
    (q : X → B) (f : X → ℝ) (η : ℝ) (x : X) :
    x ∈ largeAverageChange μ p q f η ↔
      η ≤ |conditionalAverage μ q f x - conditionalAverage μ p f x| := by
  simp only [largeAverageChange, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Finite weighted second-moment bound, also valid at threshold zero. -/
theorem mass_large_abs_mul_sq_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (g : X → ℝ) {η : ℝ} (hη : 0 ≤ η) :
    mass μ (Finset.univ.filter fun x => η ≤ |g x|) * η ^ 2 ≤ normSq μ g := by
  rw [mass, Finset.sum_mul]
  calc
    _ ≤ ∑ x ∈ Finset.univ.filter (fun x => η ≤ |g x|), μ x * (g x) ^ 2 := by
      apply Finset.sum_le_sum
      intro x hx
      have h := (sq_le_sq₀ hη (abs_nonneg (g x))).mpr (Finset.mem_filter.mp hx).2
      rw [sq_abs] at h
      exact mul_le_mul_of_nonneg_left h (hμ x)
    _ ≤ ∑ x, μ x * (g x) ^ 2 := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro x _ _
      exact mul_nonneg (hμ x) (sq_nonneg _)
    _ = _ := rfl

/-- For probability weights, the squared mean absolute value is at most
its actual second moment. -/
theorem mean_abs_sq_le_normSq {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (g : X → ℝ) : (mean μ fun x => |g x|) ^ 2 ≤ normSq μ g := by
  have h := weighted_sum_sq_le hμ.1 (fun x => |g x|)
  rw [hμ.2, one_mul] at h
  simpa only [mean, normSq, sq_abs] using h

variable [Fintype A] [Fintype B]

/-- The mass of large actual changes is paid for by the exact energy gap. -/
theorem largeAverageChange_mass_mul_sq_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) {η : ℝ} (hη : 0 ≤ η) :
    mass μ (largeAverageChange μ p q f η) * η ^ 2 ≤
      partitionEnergy μ q f - partitionEnergy μ p f := by
  rw [partitionEnergy_refinement_identity hμ p q f hpq]
  exact mass_large_abs_mul_sq_le hμ _ hη

/-- A positive threshold gives the usual exceptional-mass quotient. -/
theorem largeAverageChange_mass_le {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) {η : ℝ} (hη : 0 < η) :
    mass μ (largeAverageChange μ p q f η) ≤
      (partitionEnergy μ q f - partitionEnergy μ p f) / η ^ 2 := by
  exact (le_div_iff₀ (sq_pos_of_pos hη)).mpr
    (largeAverageChange_mass_mul_sq_le hμ p q f hpq hη.le)

/-- A prescribed small energy gap bounds exceptional mass by `ε`. -/
theorem largeAverageChange_mass_le_of_gap {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) {η ε : ℝ} (hη : 0 < η)
    (hgap : partitionEnergy μ q f - partitionEnergy μ p f ≤ ε * η ^ 2) :
    mass μ (largeAverageChange μ p q f η) ≤ ε := by
  have h := largeAverageChange_mass_mul_sq_le hμ p q f hpq hη.le
  exact (mul_le_mul_iff_left₀ (sq_pos_of_pos hη)).mp (by
    simpa only [mul_comm] using h.trans hgap)

/-- The squared mean absolute change is bounded by the refinement energy gap. -/
theorem mean_abs_average_change_sq_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (p : X → A) (q : X → B)
    (f : X → ℝ) (hpq : p.FactorsThrough q) :
    (mean μ fun x => |conditionalAverage μ q f x - conditionalAverage μ p f x|) ^ 2 ≤
      partitionEnergy μ q f - partitionEnergy μ p f := by
  rw [partitionEnergy_refinement_identity hμ.1 p q f hpq]
  exact mean_abs_sq_le_normSq hμ _

/-- An energy gap at most `ε²` makes the mean absolute change at most `ε`. -/
theorem mean_abs_average_change_le_of_gap {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (p : X → A) (q : X → B)
    (f : X → ℝ) (hpq : p.FactorsThrough q) {ε : ℝ} (hε : 0 ≤ ε)
    (hgap : partitionEnergy μ q f - partitionEnergy μ p f ≤ ε ^ 2) :
    (mean μ fun x => |conditionalAverage μ q f x - conditionalAverage μ p f x|) ≤ ε := by
  have h := (mean_abs_average_change_sq_le hμ p q f hpq).trans hgap
  have hm : 0 ≤ mean μ (fun x =>
      |conditionalAverage μ q f x - conditionalAverage μ p f x|) :=
    Finset.sum_nonneg (fun x _ => mul_nonneg (hμ.1 x) (abs_nonneg _))
  exact (sq_le_sq₀ hm hε).mp h

/-- Losing at least `η` from a specified coarse density is one of the
large-change events, so its actual mass has the same bound. -/
theorem density_drop_mass_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (q : X → B) (f : X → ℝ) (hpq : p.FactorsThrough q)
    (d : ℝ) {η : ℝ} (hη : 0 < η) :
    mass μ (Finset.univ.filter fun x =>
      d ≤ conditionalAverage μ p f x ∧ conditionalAverage μ q f x < d - η) ≤
      (partitionEnergy μ q f - partitionEnergy μ p f) / η ^ 2 := by
  refine (mass_mono hμ ?_).trans (largeAverageChange_mass_le hμ p q f hpq hη)
  intro x hx
  obtain ⟨hp, hq⟩ := (Finset.mem_filter.mp hx).2
  rw [mem_largeAverageChange]
  have h := neg_le_abs (conditionalAverage μ q f x - conditionalAverage μ p f x)
  linarith

/-- Fine cells above the slightly lower threshold retain all coarse dense
mass except for the explicitly controlled energy-gap loss. -/
theorem dense_mass_le_fine_dense_mass_add_gap {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f : X → ℝ)
    (hpq : p.FactorsThrough q) (d : ℝ) {η : ℝ} (hη : 0 < η) :
    mass μ (Finset.univ.filter fun x => d ≤ conditionalAverage μ p f x) ≤
      mass μ (Finset.univ.filter fun x => d - η ≤ conditionalAverage μ q f x) +
        (partitionEnergy μ q f - partitionEnergy μ p f) / η ^ 2 := by
  let C := Finset.univ.filter fun x => d ≤ conditionalAverage μ p f x
  let F := Finset.univ.filter fun x => d - η ≤ conditionalAverage μ q f x
  let B := Finset.univ.filter fun x =>
    d ≤ conditionalAverage μ p f x ∧ conditionalAverage μ q f x < d - η
  have hsub : C ⊆ F ∪ B := by
    intro x hx
    have hc := (Finset.mem_filter.mp hx).2
    by_cases hf : d - η ≤ conditionalAverage μ q f x
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hf⟩)
    · exact Finset.mem_union_right _
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc, lt_of_not_ge hf⟩)
  have hmass := (mass_mono hμ hsub).trans (mass_union_le hμ F B)
  have hbad := density_drop_mass_le hμ p q f hpq d hη
  exact hmass.trans (add_le_add le_rfl hbad)

end SingletonTransfer.Regularity
