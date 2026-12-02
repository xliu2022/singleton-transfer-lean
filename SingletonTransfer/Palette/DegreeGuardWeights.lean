module

public import SingletonTransfer.Palette.CoordinateDegreeCloning
public import SingletonTransfer.Palette.CoordinateDegreeWeights
public import SingletonTransfer.Palette.EmpiricalWeights

/-!
# Explicit positive rational weights for a degree guard

Prescribed colors and sampled positions are kept as separate colors. A
small uniform component gives every color positive mass. Natural counts
realize these weights with an explicitly bounded denominator.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v

theorem conditionalDegree_mono_weights {k : ℕ} {V : Type u}
    (P : Palette k V) {μ ν : V → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hμν : ∀ x, μ x ≤ ν x)
    (s : Fin k) (x : V) : conditionalDegree P μ s x ≤ conditionalDegree P ν s x := by
  apply Finset.sum_le_sum
  intro t _
  by_cases ht : t s = x
  · simp only [ht, ite_true]
    exact Finset.prod_le_prod₀ (fun i _ => hμ (t i)) (fun i _ => hμν (t i))
  · simp only [ht, ite_false, le_refl]

def degreeGuardDenominator (B : Type u) [Fintype B] (m T : ℕ) : ℕ :=
  T * m * (Fintype.card B + m)

def degreeGuardCounts (B : Type u) [Fintype B] (m T : ℕ) : B ⊕ Fin m → ℕ :=
  Sum.elim (fun _ => m) (fun _ => (T - 1) * (Fintype.card B + m) + m)

def degreeGuardWeight (B : Type u) [Fintype B] (m T : ℕ) (x : B ⊕ Fin m) : ℝ :=
  (degreeGuardCounts B m T x : ℝ) / degreeGuardDenominator B m T

def degreeGuardBaseWeight (B : Type u) (m : ℕ) : B ⊕ Fin m → ℝ :=
  Sum.elim (fun _ => 0) (fun _ => 1 / (m : ℝ))

variable {B : Type u} [Fintype B] {m T : ℕ}

theorem degreeGuardDenominator_pos (hm : 0 < m) (hT : 1 ≤ T) :
    0 < degreeGuardDenominator B m T := by
  unfold degreeGuardDenominator
  exact Nat.mul_pos (Nat.mul_pos (by omega) hm) (by omega)

theorem degreeGuardCounts_pos (hm : 0 < m) (x : B ⊕ Fin m) :
    0 < degreeGuardCounts B m T x := by
  cases x <;> simp only [degreeGuardCounts, Sum.elim_inl, Sum.elim_inr]
  · exact hm
  · omega

theorem sum_degreeGuardCounts (hT : 1 ≤ T) :
    (∑ x : B ⊕ Fin m, degreeGuardCounts B m T x) = degreeGuardDenominator B m T := by
  simp only [degreeGuardCounts, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, degreeGuardDenominator]
  conv_rhs => rw [← Nat.sub_add_cancel hT]
  simp only [Nat.cast_id]
  ring

theorem isProbabilityWeight_degreeGuardBaseWeight (hm : 0 < m) :
    IsProbabilityWeight (degreeGuardBaseWeight B m) := by
  constructor
  · intro x
    cases x <;> simp only [degreeGuardBaseWeight, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · simp only [degreeGuardBaseWeight, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
      Finset.sum_const_zero, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, zero_add]
    exact mul_one_div_cancel (Nat.cast_ne_zero.mpr hm.ne')

theorem isProbabilityWeight_degreeGuardWeight (hm : 0 < m) (hT : 1 ≤ T) :
    IsProbabilityWeight (degreeGuardWeight B m T) :=
  isProbabilityWeight_of_counts (degreeGuardDenominator_pos hm hT) (sum_degreeGuardCounts hT)

theorem degreeGuardWeight_pos (hm : 0 < m) (hT : 1 ≤ T) (x : B ⊕ Fin m) :
    0 < degreeGuardWeight B m T x :=
  div_pos (Nat.cast_pos.mpr (degreeGuardCounts_pos hm x))
    (Nat.cast_pos.mpr (degreeGuardDenominator_pos hm hT))

theorem degreeGuardWeight_eq_mix (hm : 0 < m) (hT : 1 ≤ T) (x : B ⊕ Fin m) :
    degreeGuardWeight B m T x =
      (1 - 1 / (T : ℝ)) * degreeGuardBaseWeight B m x +
        (1 / (T : ℝ)) * (1 / ((Fintype.card B : ℝ) + m)) := by
  have hmR : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hTR : (T : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnR : ((Fintype.card B : ℝ) + m) ≠ 0 := by positivity
  cases x <;> simp only [degreeGuardWeight, degreeGuardCounts, degreeGuardBaseWeight,
    degreeGuardDenominator, Sum.elim_inl, Sum.elim_inr, Nat.cast_mul, Nat.cast_add,
    Nat.cast_sub hT, Nat.cast_one]
  all_goals field_simp
  all_goals ring

theorem pushWeight_degreeGuardBaseWeight {V : Type v} (b : B → V) (σ : Fin m → V) :
    pushWeight (Sum.elim b σ) (degreeGuardBaseWeight B m) = empiricalWeight σ := by
  classical
  rw [empiricalWeight_eq_pushWeight]
  funext x
  simp only [pushWeight, Finset.sum_filter, Fintype.sum_sum_type]
  have hz : (∑ a : B, if Sum.elim b σ (Sum.inl a) = x then
      degreeGuardBaseWeight B m (Sum.inl a) else 0) = 0 := by
    apply Finset.sum_eq_zero
    intro a _
    split_ifs <;> rfl
  rw [hz, zero_add]
  rfl

theorem conditionalDegree_degreeGuardWeight_lower (P : Palette 3 (B ⊕ Fin m))
    (hm : 0 < m) (hT : 1 ≤ T) (s : Fin 3) (x : B ⊕ Fin m) :
    conditionalDegree P (degreeGuardBaseWeight B m) s x - 2 / T ≤
      conditionalDegree P (degreeGuardWeight B m T) s x := by
  have hw := isProbabilityWeight_degreeGuardBaseWeight (B := B) hm
  have hTR : (1 : ℝ) ≤ T := by exact_mod_cast hT
  have ht0 : 0 ≤ 1 / (T : ℝ) := by positivity
  have ht1 : 1 / (T : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr hTR
  have hmono : ∀ y, (1 - 1 / (T : ℝ)) * degreeGuardBaseWeight B m y ≤
      degreeGuardWeight B m T y := by
    intro y
    rw [degreeGuardWeight_eq_mix hm hT]
    exact le_add_of_nonneg_right (by positivity)
  have hdeg := conditionalDegree_mono_weights P
    (fun y => mul_nonneg (sub_nonneg.mpr ht1) (hw.1 y)) hmono s x
  rw [conditionalDegree_smul] at hdeg
  have hd0 := conditionalDegree_nonneg P hw.1 s x
  have hd1 := conditionalDegree_le_one_of_probabilityWeight P hw s x
  have ha := mul_nonneg (sq_nonneg (1 / (T : ℝ))) hd0
  have hb := mul_nonneg ht0 (sub_nonneg.mpr hd1)
  norm_num only [div_eq_mul_inv, one_mul] at hdeg ha hb ⊢
  nlinarith only [hdeg, ha, hb]

end SingletonTransfer.Palette
