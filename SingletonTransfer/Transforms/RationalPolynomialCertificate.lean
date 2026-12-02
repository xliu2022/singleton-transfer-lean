module

public import SingletonTransfer.Transforms.CompactStability
public import Mathlib.Data.Rat.Floor
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Rational polynomial expressions with certified bounds

The syntax is deliberately small: rational constants, variables, sums,
negation and products. Evaluation, bounds and Lipschitz constants are
executable rational computations. Their real interpretations are used to
verify finite certificates for uniform scalar implications.
-/

@[expose] public section

namespace SingletonTransfer

inductive RationalPolynomial (n : ℕ) where
  | const : ℚ → RationalPolynomial n
  | var : Fin n → RationalPolynomial n
  | add : RationalPolynomial n → RationalPolynomial n → RationalPolynomial n
  | neg : RationalPolynomial n → RationalPolynomial n
  | mul : RationalPolynomial n → RationalPolynomial n → RationalPolynomial n
  deriving DecidableEq

namespace RationalPolynomial

variable {n : ℕ}

def evalRat (x : Fin n → ℚ) : RationalPolynomial n → ℚ
  | .const c => c
  | .var i => x i
  | .add p q => evalRat x p + evalRat x q
  | .neg p => -evalRat x p
  | .mul p q => evalRat x p * evalRat x q

noncomputable def evalReal (x : Fin n → ℝ) : RationalPolynomial n → ℝ
  | .const c => c
  | .var i => x i
  | .add p q => evalReal x p + evalReal x q
  | .neg p => -evalReal x p
  | .mul p q => evalReal x p * evalReal x q

def bound : RationalPolynomial n → ℚ
  | .const c => |c|
  | .var _ => 1
  | .add p q => bound p + bound q
  | .neg p => bound p
  | .mul p q => bound p * bound q

def lipschitz : RationalPolynomial n → ℚ
  | .const _ => 0
  | .var _ => 1
  | .add p q => lipschitz p + lipschitz q
  | .neg p => lipschitz p
  | .mul p q => lipschitz p * bound q + bound p * lipschitz q

theorem bound_nonneg (p : RationalPolynomial n) : 0 ≤ p.bound := by
  induction p with
  | const c => exact abs_nonneg c
  | var i => exact zero_le_one
  | add p q hp hq => exact add_nonneg hp hq
  | neg p hp => exact hp
  | mul p q hp hq => exact mul_nonneg hp hq

theorem lipschitz_nonneg (p : RationalPolynomial n) : 0 ≤ p.lipschitz := by
  induction p with
  | const c => exact le_refl 0
  | var i => exact zero_le_one
  | add p q hp hq => exact add_nonneg hp hq
  | neg p hp => exact hp
  | mul p q hp hq =>
    exact add_nonneg (mul_nonneg hp q.bound_nonneg) (mul_nonneg p.bound_nonneg hq)

theorem eval_cast (p : RationalPolynomial n) (x : Fin n → ℚ) :
    (p.evalRat x : ℝ) = p.evalReal (fun i => (x i : ℝ)) := by
  induction p with
  | const c => rfl
  | var i => rfl
  | add p q hp hq => simp only [evalRat, evalReal, Rat.cast_add, hp, hq]
  | neg p hp => simp only [evalRat, evalReal, Rat.cast_neg, hp]
  | mul p q hp hq => simp only [evalRat, evalReal, Rat.cast_mul, hp, hq]

theorem continuous_evalReal (p : RationalPolynomial n) :
    Continuous (fun x : Fin n → ℝ => p.evalReal x) := by
  induction p with
  | const c => exact continuous_const
  | var i => exact continuous_apply i
  | add p q hp hq => exact hp.add hq
  | neg p hp => exact hp.neg
  | mul p q hp hq => exact hp.mul hq

theorem abs_evalReal_le (p : RationalPolynomial n) {x : Fin n → ℝ}
    (hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1)) :
    |p.evalReal x| ≤ (p.bound : ℝ) := by
  induction p with
  | const c => simp only [evalReal, bound, Rat.cast_abs, le_refl]
  | var i =>
    change |x i| ≤ (1 : ℚ)
    simpa only [Rat.cast_one, abs_of_nonneg (hx.1 i)] using hx.2 i
  | add p q hp hq =>
    change |p.evalReal x + q.evalReal x| ≤ ((p.bound + q.bound : ℚ) : ℝ)
    rw [Rat.cast_add]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | neg p hp => simpa only [evalReal, bound, abs_neg] using hp
  | mul p q hp hq =>
    change |p.evalReal x * q.evalReal x| ≤ ((p.bound * q.bound : ℚ) : ℝ)
    rw [abs_mul, Rat.cast_mul]
    exact mul_le_mul hp hq (abs_nonneg _) (Rat.cast_nonneg.mpr p.bound_nonneg)

theorem evalReal_sub_le (p : RationalPolynomial n) {x y : Fin n → ℝ} {ε : ℝ}
    (hx : x ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1))
    (hy : y ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1))
    (hε : 0 ≤ ε) (hxy : ∀ i, |x i - y i| ≤ ε) :
    |p.evalReal x - p.evalReal y| ≤ (p.lipschitz : ℝ) * ε := by
  induction p with
  | const c => simp only [evalReal, lipschitz, sub_self, abs_zero, Rat.cast_zero,
      zero_mul, le_refl]
  | var i => simpa only [evalReal, lipschitz, Rat.cast_one, one_mul] using hxy i
  | add p q hp hq =>
    change |(p.evalReal x + q.evalReal x) - (p.evalReal y + q.evalReal y)| ≤
      ((p.lipschitz + q.lipschitz : ℚ) : ℝ) * ε
    rw [show (p.evalReal x + q.evalReal x) - (p.evalReal y + q.evalReal y) =
      (p.evalReal x - p.evalReal y) + (q.evalReal x - q.evalReal y) by ring]
    rw [Rat.cast_add, add_mul]
    exact (abs_add_le _ _).trans (add_le_add hp hq)
  | neg p hp =>
    simpa only [evalReal, lipschitz, neg_sub_neg, abs_sub_comm] using hp
  | mul p q hp hq =>
    change |p.evalReal x * q.evalReal x - p.evalReal y * q.evalReal y| ≤
      ((p.lipschitz * q.bound + p.bound * q.lipschitz : ℚ) : ℝ) * ε
    have he : p.evalReal x * q.evalReal x - p.evalReal y * q.evalReal y =
        (p.evalReal x - p.evalReal y) * q.evalReal x +
          p.evalReal y * (q.evalReal x - q.evalReal y) := by ring
    rw [he]
    have h₁ : |(p.evalReal x - p.evalReal y) * q.evalReal x| ≤
        ((p.lipschitz : ℝ) * ε) * (q.bound : ℝ) := by
      rw [abs_mul]
      exact mul_le_mul hp (q.abs_evalReal_le hx) (abs_nonneg _)
        (mul_nonneg (Rat.cast_nonneg.mpr p.lipschitz_nonneg) hε)
    have h₂ : |p.evalReal y * (q.evalReal x - q.evalReal y)| ≤
        (p.bound : ℝ) * ((q.lipschitz : ℝ) * ε) := by
      rw [abs_mul]
      exact mul_le_mul (p.abs_evalReal_le hy) hq (abs_nonneg _)
        (Rat.cast_nonneg.mpr p.bound_nonneg)
    have h := (abs_add_le _ _).trans (add_le_add h₁ h₂)
    push_cast
    nlinarith only [h]

end RationalPolynomial
end SingletonTransfer
