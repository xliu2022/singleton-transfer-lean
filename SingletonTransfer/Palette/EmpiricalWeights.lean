module

public import SingletonTransfer.Weighted.EmpiricalSampling
public import SingletonTransfer.Palette.OptimalSupport

/-!
# Empirical palette weights

A sample of length `m` supplies integer color counts and a weighting with
denominator exactly `m`. For rainbow palettes its expected value is the
original value multiplied by the exact injective-position probability.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} {k m : ℕ}

noncomputable def empiricalCount (x : Fin m → V) (v : V) : ℕ := by
  classical
  exact (Finset.univ.filter (fun i => x i = v)).card

noncomputable def empiricalWeight (x : Fin m → V) (v : V) : ℝ :=
  (empiricalCount x v : ℝ) / (m : ℝ)

noncomputable def sampleSupport (x : Fin m → V) : Finset V := by
  classical
  exact Finset.univ.image x

@[simp] theorem mem_sampleSupport (x : Fin m → V) (v : V) :
    v ∈ sampleSupport x ↔ ∃ i, x i = v := by
  classical
  simp [sampleSupport]

theorem card_sampleSupport_le (x : Fin m → V) : (sampleSupport x).card ≤ m := by
  classical
  exact Finset.card_image_le.trans_eq (by simp : (Finset.univ : Finset (Fin m)).card = m)

theorem empiricalCount_eq_zero_of_not_mem {x : Fin m → V} {v : V}
    (hv : v ∉ sampleSupport x) : empiricalCount x v = 0 := by
  classical
  have hx (i : Fin m) : x i ≠ v := fun hi => hv ((mem_sampleSupport x v).mpr ⟨i, hi⟩)
  simp [empiricalCount, hx]

theorem empiricalWeight_eq_pushWeight (x : Fin m → V) :
    empiricalWeight x = pushWeight x (uniformFinWeight m) := by
  classical
  funext v
  simp only [empiricalWeight, empiricalCount, pushWeight, uniformFinWeight,
    Finset.sum_const, nsmul_eq_mul, mul_one_div]

variable [Fintype V]

theorem isProbabilityWeight_empiricalWeight (x : Fin m → V) (hm : 0 < m) :
    IsProbabilityWeight (empiricalWeight x) := by
  rw [empiricalWeight_eq_pushWeight]
  exact (isProbabilityWeight_uniformFinWeight hm).pushWeight x

theorem sum_empiricalCount (x : Fin m → V) : (∑ v, empiricalCount x v) = m := by
  classical
  simpa only [empiricalCount, Finset.mem_univ, Finset.filter_true, Finset.card_univ,
    Fintype.card_fin] using
      Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset (Fin m)) Finset.univ x

theorem sum_empiricalCount_sampleSupport (x : Fin m → V) :
    (∑ v : sampleSupport x, empiricalCount x v.val) = m := by
  classical
  calc
    _ = ∑ v ∈ sampleSupport x, empiricalCount x v := Finset.sum_coe_sort _ _
    _ = ∑ v, empiricalCount x v := Finset.sum_subset (Finset.subset_univ _)
      (fun v _ hv => empiricalCount_eq_zero_of_not_mem hv)
    _ = m := sum_empiricalCount x

theorem weightSupport_empiricalWeight (x : Fin m → V) (hm : 0 < m) :
    weightSupport (empiricalWeight x) = sampleSupport x := by
  classical
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  ext v
  rw [mem_weightSupport, empiricalWeight, div_pos_iff_of_pos_right hmR, Nat.cast_pos,
    empiricalCount, Finset.card_pos, Finset.filter_nonempty_iff, mem_sampleSupport]
  simp only [Finset.mem_univ, true_and]

theorem weightedValue_empiricalWeight_induce (P : Palette k V) (x : Fin m → V)
    (hm : 0 < m) :
    weightedValue (P.induce (sampleSupport x))
      (fun v => (empiricalCount x v.val : ℝ) / (m : ℝ)) =
      weightedValue P (empiricalWeight x) := by
  have hv := weightedValue_induce_weightSupport P (isProbabilityWeight_empiricalWeight x hm).1
  rw [weightSupport_empiricalWeight x hm] at hv
  simpa only [empiricalWeight] using hv

theorem isProbabilityWeight_empiricalWeight_sampleSupport (x : Fin m → V) (hm : 0 < m) :
    IsProbabilityWeight (fun v : sampleSupport x => (empiricalCount x v.val : ℝ) / (m : ℝ)) := by
  have hp := (isProbabilityWeight_empiricalWeight x hm).restrictSupport
  rw [weightSupport_empiricalWeight x hm] at hp
  simpa only [empiricalWeight] using hp

omit [Fintype V] in
private theorem weightedValue_empiricalWeight_eq_sum (P : Palette k V) (x : Fin m → V) :
    weightedValue P (empiricalWeight x) =
      ∑ a : Fin k → Fin m, if x ∘ a ∈ P.tuples then (1 / (m : ℝ)) ^ k else 0 := by
  classical
  rw [empiricalWeight_eq_pushWeight, weightedValue_pushWeight]
  simp only [uniformFinWeight, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private theorem sum_allowed_sample_weight (P : Palette k V) (hP : P.Rainbow)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (a : Fin k → Fin m)
    [DecidablePred (Function.Injective : (Fin k → Fin m) → Prop)] :
    (∑ x : Fin m → V, if x ∘ a ∈ P.tuples then piWeight (fun _ : Fin m => μ) x else 0) =
      if Function.Injective a then weightedValue P μ else 0 := by
  classical
  by_cases ha : Function.Injective a
  · simpa only [ite_eq_left ha, piWeight] using sum_allowed_restriction_weight P hμ a ha
  · have hnone (x : Fin m → V) : x ∘ a ∉ P.tuples := by
      intro hx
      apply ha
      intro i j hij
      exact hP _ hx (congrArg x hij)
    simp only [ite_eq_right ha, ite_eq_right (hnone _), Finset.sum_const_zero]

/-- Exact expected empirical value under the actual independent sample law. -/
theorem mean_weightedValue_empiricalWeight (P : Palette k V) (hP : P.Rainbow)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) (m : ℕ) :
    mean (piWeight (fun _ : Fin m => μ))
      (fun x => weightedValue P (empiricalWeight x)) =
      (m.descFactorial k : ℝ) / (m : ℝ) ^ k * weightedValue P μ := by
  classical
  calc
    _ = ∑ a : Fin k → Fin m, (1 / (m : ℝ)) ^ k *
        (if Function.Injective a then weightedValue P μ else 0) := by
      simp only [mean, weightedValue_empiricalWeight_eq_sum, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro a _
      rw [← sum_allowed_sample_weight P hP hμ a, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      split_ifs <;> ring
    _ = (1 / (m : ℝ)) ^ k *
        ∑ a : Fin k → Fin m, if Function.Injective a then weightedValue P μ else 0 :=
      (Finset.mul_sum _ _ _).symm
    _ = (m.descFactorial k : ℝ) / (m : ℝ) ^ k * weightedValue P μ := by
      rw [sum_injective_position_constant]
      simp only [div_pow, one_pow]
      ring

/-- Empirical sampling loses at most the sharp birthday error. -/
theorem weightedValue_sub_choose_div_le_mean_empirical (P : Palette k V) (hP : P.Rainbow)
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {m : ℕ} (hm : 0 < m) :
    weightedValue P μ - (k.choose 2 : ℝ) / (m : ℝ) ≤
      mean (piWeight (fun _ : Fin m => μ)) (fun x => weightedValue P (empiricalWeight x)) := by
  rw [mean_weightedValue_empiricalWeight P hP hμ m]
  have hmain := mul_le_mul_of_nonneg_right (one_sub_choose_div_le_descFactorial_div_pow hm k)
    (weightedValue_nonneg P hμ.1)
  have herr := mul_le_mul_of_nonneg_left (weightedValue_le_one P hμ)
    (by positivity : (0 : ℝ) ≤ (k.choose 2 : ℝ) / (m : ℝ))
  nlinarith only [hmain, herr]

end SingletonTransfer.Palette
