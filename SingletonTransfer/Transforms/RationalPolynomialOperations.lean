module

public import SingletonTransfer.Transforms.RationalPolynomialCertificate
public import Mathlib.Data.Fin.Tuple.Basic

/-! # Arithmetic operations and finite sums for rational certificates -/

@[expose] public section

namespace SingletonTransfer.RationalPolynomial

open scoped BigOperators

variable {n : ℕ}

instance : Add (RationalPolynomial n) := ⟨.add⟩
instance : Neg (RationalPolynomial n) := ⟨.neg⟩
instance : Sub (RationalPolynomial n) := ⟨fun p q => .add p (.neg q)⟩
instance : Mul (RationalPolynomial n) := ⟨.mul⟩
instance (a : ℕ) : OfNat (RationalPolynomial n) a := ⟨.const a⟩

def pow (p : RationalPolynomial n) : ℕ → RationalPolynomial n
  | 0 => 1
  | k+1 => pow p k * p

instance : Pow (RationalPolynomial n) ℕ := ⟨pow⟩

@[simp] theorem evalReal_add (p q : RationalPolynomial n) (x : Fin n → ℝ) :
    (p + q).evalReal x = p.evalReal x + q.evalReal x := rfl

@[simp] theorem evalReal_neg (p : RationalPolynomial n) (x : Fin n → ℝ) :
    (-p).evalReal x = -p.evalReal x := rfl

@[simp] theorem evalReal_sub (p q : RationalPolynomial n) (x : Fin n → ℝ) :
    (p - q).evalReal x = p.evalReal x - q.evalReal x := by
  change p.evalReal x + -q.evalReal x = _
  exact sub_eq_add_neg _ _ |>.symm

@[simp] theorem evalReal_mul (p q : RationalPolynomial n) (x : Fin n → ℝ) :
    (p * q).evalReal x = p.evalReal x * q.evalReal x := rfl

@[simp] theorem evalReal_const (c : ℚ) (x : Fin n → ℝ) :
    (const c : RationalPolynomial n).evalReal x = (c : ℝ) := rfl

@[simp] theorem evalReal_ofNat (a : ℕ) (x : Fin n → ℝ) :
    (OfNat.ofNat a : RationalPolynomial n).evalReal x = (a : ℝ) := by
  change ((a : ℚ) : ℝ) = (a : ℝ)
  exact Rat.cast_natCast a

@[simp] theorem evalReal_zero (x : Fin n → ℝ) :
    (0 : RationalPolynomial n).evalReal x = 0 := Rat.cast_zero

@[simp] theorem evalReal_one (x : Fin n → ℝ) :
    (1 : RationalPolynomial n).evalReal x = 1 := Rat.cast_one

@[simp] theorem evalReal_two (x : Fin n → ℝ) :
    (2 : RationalPolynomial n).evalReal x = 2 := Rat.cast_ofNat 2

@[simp] theorem evalReal_var (i : Fin n) (x : Fin n → ℝ) :
    (var i).evalReal x = x i := rfl

@[simp] theorem evalReal_pow (p : RationalPolynomial n) (a : ℕ) (x : Fin n → ℝ) :
    (p ^ a).evalReal x = p.evalReal x ^ a := by
  induction a with
  | zero => change (1 : RationalPolynomial n).evalReal x = _; simp only [evalReal_one, pow_zero]
  | succ a ha =>
    change (p^a * p).evalReal x = _
    rw [evalReal_mul, ha, pow_succ]

def sumFin : (a : ℕ) → (Fin a → RationalPolynomial n) → RationalPolynomial n
  | 0, _ => 0
  | a+1, f => f 0 + sumFin a (fun i => f i.succ)

@[simp] theorem evalReal_sumFin (a : ℕ) (f : Fin a → RationalPolynomial n)
    (x : Fin n → ℝ) : (sumFin a f).evalReal x = ∑ i, (f i).evalReal x := by
  induction a with
  | zero => simp only [sumFin, evalReal_zero, Finset.univ_eq_empty,
      Finset.sum_empty]
  | succ a ha =>
    rw [sumFin, evalReal_add, ha, Fin.sum_univ_succ]

end SingletonTransfer.RationalPolynomial
