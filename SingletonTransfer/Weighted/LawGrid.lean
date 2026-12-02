module

public import SingletonTransfer.Weighted.LawDistance
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Ring

/-! Finite colour codes for actual probability laws with uniform distance control. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {A : Type u} [Fintype A]

def lawGrid (K : ℕ) (μ : A → ℝ) : A → Fin (K+1) := fun a =>
  ⟨min K ⌊(K : ℝ) * μ a⌋₊, Nat.lt_succ_of_le (Nat.min_le_left _ _)⟩

theorem lawGrid_val {K : ℕ} {μ : A → ℝ} (hμ : Palette.IsProbabilityWeight μ) (a : A) :
    (lawGrid K μ a).val = ⌊(K : ℝ) * μ a⌋₊ := by
  apply Nat.min_eq_right
  have h : (K : ℝ) * μ a ≤ K := mul_le_of_le_one_right (Nat.cast_nonneg _) (hμ.le_one a)
  exact (Nat.floor_mono h).trans_eq (Nat.floor_natCast K)

theorem lawDistance_le_of_lawGrid_eq {K : ℕ} (hK : 0 < K) {μ ν : A → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (heq : lawGrid K μ = lawGrid K ν) :
    lawDistance μ ν ≤ (Fintype.card A : ℝ) / K := by
  have hKR : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hpoint (a : A) : |μ a - ν a| ≤ 1/(K : ℝ) := by
    have hf : ⌊(K : ℝ) * μ a⌋₊ = ⌊(K : ℝ) * ν a⌋₊ := by
      have h := congrArg Fin.val (congrFun heq a)
      simpa only [lawGrid_val hμ a, lawGrid_val hν a] using h
    have hμlo := Nat.floor_le (mul_nonneg hKR.le (hμ.1 a))
    have hμhi := Nat.lt_floor_add_one ((K : ℝ)*μ a)
    have hνlo := Nat.floor_le (mul_nonneg hKR.le (hν.1 a))
    have hνhi := Nat.lt_floor_add_one ((K : ℝ)*ν a)
    rw [hf] at hμlo hμhi
    apply (le_div_iff₀ hKR).mpr
    rw [mul_comm, ← abs_of_pos hKR, ← abs_mul]
    apply abs_le.mpr
    constructor <;> nlinarith only [hμlo, hμhi, hνlo, hνhi]
  calc
    _ ≤ ∑ _a : A, 1/(K : ℝ) := Finset.sum_le_sum fun a _ => hpoint a
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div]

/-- A finite code alphabet is fixed before the actual laws. Equal codes
force their full finite law distance to be smaller than the requested error. -/
theorem exists_law_grid {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, 0 < K ∧ ∀ μ ν : A → ℝ,
      Palette.IsProbabilityWeight μ → Palette.IsProbabilityWeight ν →
      lawGrid K μ = lawGrid K ν → lawDistance μ ν < η := by
  obtain ⟨K, hKlarge⟩ := exists_nat_gt ((Fintype.card A : ℝ)/η)
  have hKR : (0 : ℝ) < K :=
    (div_nonneg (Nat.cast_nonneg _) hη.le).trans_lt hKlarge
  have hK : 0 < K := Nat.cast_pos.mp hKR
  refine ⟨K, hK, ?_⟩
  intro μ ν hμ hν heq
  apply (lawDistance_le_of_lawGrid_eq hK hμ hν heq).trans_lt
  apply (div_lt_iff₀ hKR).mpr
  have h := (div_lt_iff₀ hη).mp hKlarge
  simpa only [mul_comm] using h

end SingletonTransfer.WeightedKernel
