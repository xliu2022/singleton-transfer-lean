module

public import SingletonTransfer.Regularity.Relative
public import SingletonTransfer.Regularity.FiniteEnergy
public import SingletonTransfer.Reduced.SamplingBasic

/-!
# Actual cell regularity and uniform weighted witnesses

Uniform cell averages are exactly the relative densities of the underlying
finite sets. A failed relative-regularity test gives the mass and discrepancy
witnesses used by the finite energy increment argument.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel
open Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} [Fintype X]

/-- The actual finite set of points with one specified partition label. -/
def labelCell (p : X → A) (a : A) : Finset X :=
  Finset.univ.filter fun x => p x = a

@[simp] theorem mem_labelCell (p : X → A) (a : A) (x : X) :
    x ∈ labelCell p a ↔ p x = a := by
  simp only [labelCell, Finset.mem_filter, Finset.mem_univ, true_and]

theorem mass_uniform (S : Finset X) :
    mass (uniformWeight X) S = (S.card : ℝ) / Fintype.card X := by
  simp only [mass, uniformWeight, Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem cellMass_uniform (p : X → A) (a : A) :
    cellMass (uniformWeight X) p a =
      ((labelCell p a).card : ℝ) / Fintype.card X := by
  exact mass_uniform (labelCell p a)

/-- Integrating an indicator against a uniformly weighted function is an
ordinary sum over the indicated set, divided by the ambient size. -/
theorem inner_uniform_indicator (f : X → ℝ) (S : Finset X) :
    inner (uniformWeight X) f (indicator S) =
      (∑ x ∈ S, f x) / Fintype.card X := by
  simp [WeightedKernel.inner, uniformWeight, indicator, Finset.sum_ite_mem,
    div_eq_mul_inv, Finset.sum_mul, mul_comm]

variable [DecidableEq X]

omit [Fintype X] in
theorem sum_indicator_inter (E S : Finset X) :
    (∑ x ∈ S, indicator E x) = ((E ∩ S).card : ℝ) := by
  calc
    _ = ∑ _x ∈ S.filter (fun x => x ∈ E), (1 : ℝ) := by
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ E <;> simp [WeightedKernel.indicator, hx]
    _ = ((S.filter (fun x => x ∈ E)).card : ℝ) := by simp
    _ = _ := by
      have hs : S.filter (fun x => x ∈ E) = E ∩ S := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_inter, and_comm]
      rw [hs]

theorem cellTotal_uniform_indicator (p : X → A) (E : Finset X) (a : A) :
    cellTotal (uniformWeight X) p (indicator E) a =
      ((E ∩ labelCell p a).card : ℝ) / Fintype.card X := by
  change (∑ x ∈ labelCell p a, uniformWeight X x * indicator E x) = _
  simp only [uniformWeight, ← Finset.mul_sum, sum_indicator_inter]
  ring

variable [Nonempty X]

/-- The conditional average of an actual edge indicator is exactly the
relative density inside its actual label cell, including empty cells. -/
theorem cellAverage_uniform_indicator (p : X → A) (E : Finset X) (a : A) :
    cellAverage (uniformWeight X) p (indicator E) a =
      relativeDensity E (labelCell p a) := by
  have hn : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [cellAverage, cellMass_uniform, cellTotal_uniform_indicator, relativeDensity]
  exact div_div_div_cancel_right₀ hn _ _

theorem conditionalAverage_uniform_indicator_of_mem (p : X → A) (E : Finset X)
    (a : A) {x : X} (hx : x ∈ labelCell p a) :
    conditionalAverage (uniformWeight X) p (indicator E) x =
      relativeDensity E (labelCell p a) := by
  rw [conditionalAverage, (mem_labelCell p a x).mp hx, cellAverage_uniform_indicator]

/-- On a subset of one old cell, the weighted averaging error is precisely
the unnormalized edge discrepancy divided by the number of ambient points. -/
theorem inner_uniform_cell_discrepancy (p : X → A) (E : Finset X) (a : A)
    {S : Finset X} (hS : S ⊆ labelCell p a) :
    inner (uniformWeight X)
      (fun x => indicator E x - conditionalAverage (uniformWeight X) p (indicator E) x)
      (indicator S) =
      discrepancy E S (relativeDensity E (labelCell p a)) / Fintype.card X := by
  rw [inner_uniform_indicator]
  have hsum : (∑ x ∈ S,
      (indicator E x - conditionalAverage (uniformWeight X) p (indicator E) x)) =
      ∑ x ∈ S, (indicator E x - relativeDensity E (labelCell p a)) := by
    apply Finset.sum_congr rfl
    intro x hx
    rw [conditionalAverage_uniform_indicator_of_mem p E a (hS hx)]
  rw [hsum, Finset.sum_sub_distrib, sum_indicator_inter,
    Finset.sum_const, nsmul_eq_mul]
  simp only [discrepancy, mul_comm]

/-- A failed test of actual relative regularity gives the exact mass-size
and normalized discrepancy bounds needed for a cellwise energy increment. -/
theorem exists_uniform_cell_witness (p : X → A) (E : Finset X) (a : A)
    (test : Finset X → Prop) {δ : ℝ}
    (hbad : ¬ RegularOn E (labelCell p a) test
      (relativeDensity E (labelCell p a)) δ) :
    ∃ S : Finset X, test S ∧ S ⊆ labelCell p a ∧
      δ * cellMass (uniformWeight X) p a ≤ mass (uniformWeight X) S ∧
      δ * mass (uniformWeight X) S ≤
        |inner (uniformWeight X)
          (fun x => indicator E x - conditionalAverage (uniformWeight X) p (indicator E) x)
          (indicator S)| := by
  unfold RegularOn at hbad
  push Not at hbad
  obtain ⟨S, htest, hS, hsize, hdev⟩ := hbad
  have hn : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨S, htest, hS, ?_, ?_⟩
  · rw [cellMass_uniform, mass_uniform, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsize hn.le
  · rw [mass_uniform, inner_uniform_cell_discrepancy p E a hS,
      abs_div, abs_of_pos hn, abs_discrepancy_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hdev.le (Nat.cast_nonneg _)) hn.le

end SingletonTransfer.Regularity
