module

public import SingletonTransfer.Regularity.FiniteEnergy

/-!
# Energy increments under finite refinement

Refinement is the usual fiber condition `p.FactorsThrough q`: equal fine
labels have equal coarse labels. The exact energy difference is a weighted
square norm. A witness set can be made measurable by splitting every old
cell by its membership bit, and its squared discrepancy forces energy growth.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {B : Type w}
  [Fintype X] [Fintype A] [Fintype B]

omit [Fintype B] in
/-- The pairing identity for any function constant on partition cells. -/
theorem conditionalAverage_pairing_of_factors {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (f g : X → ℝ)
    (hg : g.FactorsThrough p) :
    inner μ (conditionalAverage μ p f) g = inner μ f g := by
  let g' : A → ℝ := Function.extend p g (fun _ => 0)
  have hcomp : g' ∘ p = g := funext fun x => hg.extend_apply (fun _ => 0) x
  rw [← hcomp]
  exact conditionalAverage_pairing hμ p f g'

/-- Fine averages have the same pairing with a coarse average as the coarse
average has with itself. -/
theorem refinement_pairing {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (q : X → B) (f : X → ℝ) (hpq : p.FactorsThrough q) :
    inner μ (conditionalAverage μ q f) (conditionalAverage μ p f) =
      partitionEnergy μ p f := by
  have hg : (conditionalAverage μ p f).FactorsThrough q := by
    intro x y h
    exact congrArg (cellAverage μ p f) (hpq h)
  have hq := conditionalAverage_pairing_of_factors hμ q f (conditionalAverage μ p f) hg
  have hp := conditionalAverage_pairing hμ p f (cellAverage μ p f)
  change inner μ (conditionalAverage μ p f) (conditionalAverage μ p f) = _ at hp
  rw [inner_self] at hp
  exact hq.trans hp.symm

/-- The energy gained by refinement is exactly the squared change in the
conditional average, including cells of zero probability. -/
theorem partitionEnergy_refinement_identity {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (q : X → B) (f : X → ℝ) (hpq : p.FactorsThrough q) :
    partitionEnergy μ q f - partitionEnergy μ p f =
      normSq μ (fun x => conditionalAverage μ q f x - conditionalAverage μ p f x) := by
  have hsq : normSq μ (fun x => conditionalAverage μ q f x - conditionalAverage μ p f x) =
      partitionEnergy μ q f + partitionEnergy μ p f -
        2 * inner μ (conditionalAverage μ q f) (conditionalAverage μ p f) := by
    have hp (x : X) : μ x * (conditionalAverage μ q f x - conditionalAverage μ p f x) ^ 2 =
        μ x * conditionalAverage μ q f x ^ 2 + μ x * conditionalAverage μ p f x ^ 2 -
          2 * (μ x * conditionalAverage μ q f x * conditionalAverage μ p f x) := by ring
    simp only [normSq, hp, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, partitionEnergy, inner]
  rw [refinement_pairing hμ p q f hpq] at hsq
  linarith

theorem partitionEnergy_mono {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (p : X → A) (q : X → B) (f : X → ℝ) (hpq : p.FactorsThrough q) :
    partitionEnergy μ p f ≤ partitionEnergy μ q f := by
  have h := partitionEnergy_refinement_identity hμ p q f hpq
  have hnonneg := normSq_nonneg hμ
    (fun x => conditionalAverage μ q f x - conditionalAverage μ p f x)
  linarith

omit [Fintype A] in
/-- Once a test is measurable in the fine partition, its discrepancy is
the pairing with the change of conditional averages. -/
theorem test_discrepancy_eq_refinement_pairing {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f g : X → ℝ)
    (hg : g.FactorsThrough q) :
    inner μ (fun x => f x - conditionalAverage μ p f x) g =
      inner μ (fun x => conditionalAverage μ q f x - conditionalAverage μ p f x) g := by
  have h := conditionalAverage_pairing_of_factors hμ q f g hg
  simp only [inner, mul_sub, sub_mul, Finset.sum_sub_distrib] at h ⊢
  rw [h]

/-- A measurable test gives a quantitative squared-discrepancy bound on
the energy increment. -/
theorem test_discrepancy_sq_le_increment {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (q : X → B) (f g : X → ℝ)
    (hpq : p.FactorsThrough q) (hg : g.FactorsThrough q) :
    inner μ (fun x => f x - conditionalAverage μ p f x) g ^ 2 ≤
      (partitionEnergy μ q f - partitionEnergy μ p f) * normSq μ g := by
  rw [test_discrepancy_eq_refinement_pairing hμ p q f g hg,
    partitionEnergy_refinement_identity hμ p q f hpq]
  exact inner_sq_le hμ _ _

omit [Fintype A] [Fintype B] in
/-- Refine a label by remembering whether its point lies in one witness set. -/
def splitBySet (p : X → A) (S : Finset X) : X → A × Bool :=
  fun x => (p x, decide (x ∈ S))

omit [Fintype X] [Fintype A] [Fintype B] in
theorem splitBySet_refines (p : X → A) (S : Finset X) :
    p.FactorsThrough (splitBySet p S) :=
  fun _ _ h => congrArg Prod.fst h

omit [Fintype X] [Fintype A] [Fintype B] in
theorem indicator_factors_splitBySet (p : X → A) (S : Finset X) :
    (indicator S).FactorsThrough (splitBySet p S) := by
  intro x y h
  have hb := congrArg Prod.snd h
  by_cases hx : x ∈ S <;> by_cases hy : y ∈ S <;>
    simp [indicator, splitBySet, hx, hy] at *

omit [Fintype A] [Fintype B] in
theorem normSq_indicator (μ : X → ℝ) (S : Finset X) :
    normSq μ (indicator S) = mass μ S := by
  simp only [normSq, indicator_sq]
  exact mean_indicator μ S

omit [Fintype B] in
/-- Splitting by a witness set pays for its discrepancy with an exact
factor equal to the probability of that set. -/
theorem set_discrepancy_sq_le_increment_mul_mass {μ : X → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (p : X → A) (f : X → ℝ) (S : Finset X) :
    inner μ (fun x => f x - conditionalAverage μ p f x) (indicator S) ^ 2 ≤
      (partitionEnergy μ (splitBySet p S) f - partitionEnergy μ p f) * mass μ S := by
  simpa only [normSq_indicator] using
    test_discrepancy_sq_le_increment hμ p (splitBySet p S) f (indicator S)
      (splitBySet_refines p S) (indicator_factors_splitBySet p S)

omit [Fintype B] in
/-- For probability weights, the squared witness discrepancy is bounded
by the energy gained on splitting every old cell by that witness. -/
theorem set_discrepancy_sq_le_increment {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (p : X → A) (f : X → ℝ) (S : Finset X) :
    inner μ (fun x => f x - conditionalAverage μ p f x) (indicator S) ^ 2 ≤
      partitionEnergy μ (splitBySet p S) f - partitionEnergy μ p f := by
  refine (set_discrepancy_sq_le_increment_mul_mass hμ.1 p f S).trans ?_
  exact mul_le_of_le_one_right
    (sub_nonneg.mpr (partitionEnergy_mono hμ.1 p (splitBySet p S) f (splitBySet_refines p S)))
    (mass_le_one hμ S)

omit [Fintype B] in
/-- A discrepancy at least `ε` forces an energy increase at least `ε²`. -/
theorem splitBySet_energy_increment {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (p : X → A) (f : X → ℝ) (S : Finset X)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hS : ε ≤ |inner μ (fun x => f x - conditionalAverage μ p f x) (indicator S)|) :
    partitionEnergy μ p f + ε ^ 2 ≤ partitionEnergy μ (splitBySet p S) f := by
  have h := set_discrepancy_sq_le_increment hμ p f S
  have hsq := sq_le_sq₀ hε (abs_nonneg _) |>.mpr hS
  rw [sq_abs] at hsq
  linarith

end SingletonTransfer.Regularity
