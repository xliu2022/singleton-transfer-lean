module

public import SingletonTransfer.Constructions.RootPinningSampleMap
public import SingletonTransfer.Constructions.RootCapacity
public import SingletonTransfer.Weighted.IndependentMarginals

/-!
# Actual mixed-pair probabilities in formal-root samples

Only data--data pairs can fail a required mixed tuple. Their probability
is the original data-pair probability multiplied by the square of the
data mass. Restricting independent samples to any two distinct positions
preserves this exact law.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {D : Type u} {V : Type v} {I : Type w}
  [Fintype D] [Fintype I] [DecidableEq I]

attribute [local instance] Classical.propDecidable

omit [Fintype I] [DecidableEq I] in
theorem mean_fin_two (w : D → ℝ) (F : D → D → ℝ) :
    mean (piWeight (fun _ : Fin 2 => w)) (fun z => F (z 0) (z 1)) =
      ∑ x, ∑ y, w x * w y * F x y := by
  rw [mean, ← (finTwoArrowEquiv D).symm.sum_comp]
  simp only [finTwoArrowEquiv_symm_apply, piWeight, Fin.prod_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fintype.sum_prod_type]

/-- A missing tuple only matters when both sampled positions are data. -/
def oneRootMixedBad (Q : Palette 3 V) (f : D → V) (c : V) (s : Fin 3) :
    D ⊕ Fin 1 → D ⊕ Fin 1 → Prop
  | Sum.inl x, Sum.inl y => Fin.insertNth s c ![f x, f y] ∉ Q.tuples
  | _, _ => False

omit [Fintype I] [DecidableEq I] in
theorem mean_oneRootMixedBad_eq (Q : Palette 3 V) (f : D → V) (c : V)
    (s : Fin 3) (ν : D → ℝ) (σ : ℝ) :
    mean (piWeight (fun _ : Fin 2 => rootWeight 1 σ ν))
        (fun z => if oneRootMixedBad Q f c s (z 0) (z 1) then (1 : ℝ) else 0) =
      (1 - σ) ^ 2 * mean (piWeight (fun _ : Fin 2 => ν))
        (fun z => if Fin.insertNth s c ![f (z 0), f (z 1)] ∉ Q.tuples
          then (1 : ℝ) else 0) := by
  rw [mean_fin_two _ (fun a b =>
    if oneRootMixedBad Q f c s a b then (1 : ℝ) else 0)]
  rw [mean_fin_two _ (fun x y =>
    if Fin.insertNth s c ![f x, f y] ∉ Q.tuples then (1 : ℝ) else 0)]
  rw [Fintype.sum_sum_type]
  simp only [Fintype.sum_sum_type, oneRootMixedBad, rootWeight,
    Sum.elim_inl, Sum.elim_inr, Nat.cast_one, div_one, ↓reduceIte,
    mul_zero, Finset.sum_const_zero, add_zero]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring_nf
  congr 20

omit [Fintype I] [DecidableEq I] in
theorem mean_oneRootMixedBad_le (Q : Palette 3 V) (f : D → V) (c : V)
    (s : Fin 3) {ν : D → ℝ} {σ ζ : ℝ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hζ : 0 ≤ ζ)
    (hbad : mean (piWeight (fun _ : Fin 2 => ν))
      (fun z => if Fin.insertNth s c ![f (z 0), f (z 1)] ∉ Q.tuples
        then (1 : ℝ) else 0) ≤ ζ) :
    mean (piWeight (fun _ : Fin 2 => rootWeight 1 σ ν))
      (fun z => if oneRootMixedBad Q f c s (z 0) (z 1) then (1 : ℝ) else 0) ≤ ζ := by
  rw [mean_oneRootMixedBad_eq]
  have hcoef : (1 - σ) ^ 2 ≤ 1 :=
    pow_le_one₀ (sub_nonneg.mpr hσ.2) (by linarith only [hσ.1])
  exact (mul_le_mul_of_nonneg_left hbad (sq_nonneg (1 - σ))).trans
    ((mul_le_mul_of_nonneg_right hcoef hζ).trans_eq (one_mul ζ))

theorem mean_oneRootMixedBad_at_distinct_le (Q : Palette 3 V) (f : D → V) (c : V)
    (s : Fin 3) {ν : D → ℝ} (hν : IsProbabilityWeight ν) {σ ζ : ℝ}
    (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hζ : 0 ≤ ζ)
    (hbad : mean (piWeight (fun _ : Fin 2 => ν))
      (fun z => if Fin.insertNth s c ![f (z 0), f (z 1)] ∉ Q.tuples
        then (1 : ℝ) else 0) ≤ ζ)
    (a b : I) (hab : a ≠ b) :
    mean (piWeight (fun _ : I => rootWeight 1 σ ν))
      (fun z => if oneRootMixedBad Q f c s (z a) (z b) then (1 : ℝ) else 0) ≤ ζ := by
  have hi : Function.Injective (![a, b] : Fin 2 → I) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  have he := mean_restrict_injective (fun _ : I => rootWeight 1 σ ν)
    (fun _ => isProbabilityWeight_rootWeight 1 (by decide) hσ hν) ![a, b] hi
    (fun z : Fin 2 → D ⊕ Fin 1 =>
      if oneRootMixedBad Q f c s (z 0) (z 1) then (1 : ℝ) else 0)
  change mean (piWeight (fun _ : I => rootWeight 1 σ ν))
    (fun z => if oneRootMixedBad Q f c s (z a) (z b) then (1 : ℝ) else 0) = _ at he
  rw [he]
  exact mean_oneRootMixedBad_le Q f c s hσ hζ hbad

end SingletonTransfer.Palette
