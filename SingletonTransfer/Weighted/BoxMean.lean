module

public import SingletonTransfer.Weighted.Sections
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Finite weighted box means

Repeated finite Jensen inequalities give the complete multipartite box
estimate. All averages are finite sums under actual product probability
weights; the side length may be zero and the coordinate family may be empty.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u

section Means

variable {A : Type u} [Fintype A]

theorem mean_nonneg {μ g : A → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hg : ∀ x, 0 ≤ g x) :
    0 ≤ mean μ g := Finset.sum_nonneg fun x _ => mul_nonneg (hμ x) (hg x)

theorem mean_mono {μ g h : A → ℝ} (hμ : ∀ x, 0 ≤ μ x) (hgh : ∀ x, g x ≤ h x) :
    mean μ g ≤ mean μ h :=
  Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hgh x) (hμ x)

theorem pow_mean_le_mean_pow {μ : A → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (g : A → ℝ) (hg : ∀ x, 0 ≤ g x) (r : ℕ) :
    (mean μ g) ^ r ≤ mean μ (fun x => (g x) ^ r) :=
  Real.pow_arith_mean_le_arith_mean_pow Finset.univ μ g
    (fun x _ => hμ.1 x) hμ.2 (fun x _ => hg x) r

theorem sum_pi_fin_succ {d : ℕ} (F : (Fin (d + 1) → A) → ℝ) :
    (∑ x, F x) = ∑ a, ∑ y : Fin d → A, F (Fin.cons a y) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => A)).sum_comp F,
    Fintype.sum_prod_type]
  rfl

theorem prod_pi_fin_succ {d : ℕ} (F : (Fin (d + 1) → A) → ℝ) :
    (∏ x, F x) = ∏ a, ∏ y : Fin d → A, F (Fin.cons a y) := by
  classical
  rw [← (Fin.consEquiv (fun _ : Fin (d + 1) => A)).prod_comp F,
    Fintype.prod_prod_type]
  rfl

omit [Fintype A] in
theorem piWeight_cons {d : ℕ} (μ : A → ℝ) (a : A) (y : Fin d → A) :
    piWeight (fun _ : Fin (d + 1) => μ) (Fin.cons a y) =
      μ a * piWeight (fun _ : Fin d => μ) y := by
  simp [piWeight, Fin.prod_univ_succ]

theorem mean_pi_fin_succ {d : ℕ} (μ : A → ℝ) (F : (Fin (d + 1) → A) → ℝ) :
    mean (piWeight (fun _ : Fin (d + 1) => μ)) F =
      mean μ (fun a => mean (piWeight (fun _ : Fin d => μ)) (fun y => F (Fin.cons a y))) := by
  unfold mean
  rw [sum_pi_fin_succ]
  simp only [piWeight_cons, Finset.mul_sum, mul_assoc]

theorem mean_prod_iid (μ g : A → ℝ) (L : ℕ) :
    mean (piWeight (fun _ : Fin L => μ)) (fun x => ∏ l, g (x l)) = (mean μ g) ^ L := by
  simp only [mean, piWeight, ← Finset.prod_mul_distrib]
  calc
    _ = ∏ _i : Fin L, ∑ x, μ x * g x :=
      (Fintype.prod_sum (fun (_i : Fin L) (x : A) => μ x * g x)).symm
    _ = _ := by simp only [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end Means

variable {V : Type u} {d L : ℕ}

/-- The product over every transversal of a labeled multipartite box. -/
def boxValue (F : (Fin d → V) → ℝ) (x : Fin d → Fin L → V) : ℝ :=
  ∏ a : Fin d → Fin L, F (fun i => x i (a i))

theorem boxValue_nonneg {F : (Fin d → V) → ℝ} (hF : ∀ x, 0 ≤ F x)
    (x : Fin d → Fin L → V) : 0 ≤ boxValue F x :=
  Finset.prod_nonneg fun a _ => hF (fun i => x i (a i))

theorem boxValue_cons (F : (Fin (d + 1) → V) → ℝ)
    (x : Fin L → V) (y : Fin d → Fin L → V) :
    boxValue F (Fin.cons x y) =
      boxValue (fun z => ∏ l, F (Fin.cons (x l) z)) y := by
  unfold boxValue
  rw [prod_pi_fin_succ, Finset.prod_comm]
  apply Finset.prod_congr rfl
  intro a _
  apply Finset.prod_congr rfl
  intro l _
  congr 1
  funext i
  cases i using Fin.cases <;> rfl

variable [Fintype V]

def boxMean (L : ℕ) (μ : V → ℝ) (F : (Fin d → V) → ℝ) : ℝ :=
  mean (piWeight (fun _ : Fin d => piWeight (fun _ : Fin L => μ))) (boxValue F)

theorem boxMean_succ (μ : V → ℝ) (F : (Fin (d + 1) → V) → ℝ) :
    boxMean L μ F = mean (piWeight (fun _ : Fin L => μ))
      (fun x => boxMean L μ (fun z : Fin d → V => ∏ l, F (Fin.cons (x l) z))) := by
  unfold boxMean
  rw [mean_pi_fin_succ]
  simp only [boxValue_cons]

/-- Complete box homomorphism density is at least the original density to the
number of transversals. The proof uses finite Jensen and Fubini at each step. -/
theorem pow_mean_le_boxMean {μ : V → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (F : (Fin d → V) → ℝ) (hF : ∀ x, 0 ≤ F x) (L : ℕ) :
    (mean (piWeight (fun _ : Fin d => μ)) F) ^ (L ^ d) ≤ boxMean L μ F := by
  classical
  induction d with
  | zero =>
    simp [boxMean, boxValue, mean, piWeight]
    exact le_of_eq (congrArg F (Subsingleton.elim _ _))
  | succ d ih =>
    let ν := piWeight (fun _ : Fin L => μ)
    let ω := piWeight (fun _ : Fin d => μ)
    let G : (Fin L → V) → (Fin d → V) → ℝ :=
      fun x y => ∏ l, F (Fin.cons (x l) y)
    have hν : Palette.IsProbabilityWeight ν := isProbabilityWeight_pi (fun _ => hμ)
    have hω : Palette.IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ => hμ)
    have hG (x : Fin L → V) (y : Fin d → V) : 0 ≤ G x y :=
      Finset.prod_nonneg fun l _ => hF (Fin.cons (x l) y)
    have hswap : mean ν (fun x => mean ω (G x)) =
        mean ω (fun y => (mean μ (fun a => F (Fin.cons a y))) ^ L) := by
      rw [mean_swap]
      apply Finset.sum_congr rfl
      intro y _
      congr 1
      exact mean_prod_iid μ (fun a => F (Fin.cons a y)) L
    have hbase : (mean (piWeight (fun _ : Fin (d + 1) => μ)) F) ^ L ≤
        mean ν (fun x => mean ω (G x)) := by
      rw [hswap, mean_pi_fin_succ, mean_swap]
      exact pow_mean_le_mean_pow hω (fun y => mean μ (fun a => F (Fin.cons a y)))
        (fun y => mean_nonneg hμ.1 (fun a => hF (Fin.cons a y))) L
    calc
      (mean (piWeight (fun _ : Fin (d + 1) => μ)) F) ^ (L ^ (d + 1)) =
          ((mean (piWeight (fun _ : Fin (d + 1) => μ)) F) ^ L) ^ (L ^ d) := by
        rw [← pow_mul, Nat.pow_succ']
      _ ≤ (mean ν (fun x => mean ω (G x))) ^ (L ^ d) :=
        pow_le_pow_left₀ (pow_nonneg (mean_nonneg
          (isProbabilityWeight_pi (fun _ : Fin (d + 1) => hμ)).1 hF) L) hbase _
      _ ≤ mean ν (fun x => (mean ω (G x)) ^ (L ^ d)) :=
        pow_mean_le_mean_pow hν _ (fun x => mean_nonneg hω.1 (hG x)) _
      _ ≤ mean ν (fun x => boxMean L μ (G x)) :=
        mean_mono hν.1 (fun x => ih (G x) (hG x))
      _ = boxMean L μ F := (boxMean_succ μ F).symm

end SingletonTransfer.WeightedKernel
