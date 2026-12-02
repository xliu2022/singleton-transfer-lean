module

public import SingletonTransfer.Transforms.RationalPolynomialOperations
public import SingletonTransfer.Transforms.TernaryRepairStability

/-!
# Rational polynomial encoding of the ternary repair conditions

The crossing variable replaces the maximum defining `phi`. Every entry
of the input and output arrays is a rational polynomial, so the scalar
repair implication can be certified by finite rational grid checks.
-/

@[expose] public section

namespace SingletonTransfer.TernaryPolynomial

open scoped BigOperators
open RationalPolynomial

abbrev Poly (q : ℕ) := RationalPolynomial (q+4)

def root (q : ℕ) (i : Fin q) : Poly q := .var (i.castAdd 4)
def scalar (q : ℕ) (i : Fin 4) : Poly q := .var (i.natAdd q)
def a (q : ℕ) : Poly q := scalar q 0
def s (q : ℕ) : Poly q := scalar q 1
def z (q : ℕ) : Poly q := scalar q 2
def error (q : ℕ) : Poly q := scalar q 3

def mass (q : ℕ) (v : Fin q → Poly q) : Poly q := sumFin q v
def squares (q : ℕ) (v : Fin q → Poly q) : Poly q := sumFin q (fun i => v i ^ 2)

def rootDegree (q : ℕ) (t : Poly q) : Poly q :=
  1 - .const (2 / (q : ℚ)) * t - .const (((q : ℚ)-2)/(q : ℚ)^2) * t^2

def gap (q : ℕ) : Poly q :=
  .const (2/(q : ℚ)) * s q * (1 - .const (1/(q : ℚ)) * s q) -
    (1-a q) * (1-s q)^2

def rootAvailable (q : ℕ) (v : Fin q → Poly q) (i : Fin q) : Poly q :=
  1 - 2*v i + 2*v i^2 - squares q v

def mixedAvailable (q : ℕ) (v : Fin q → Poly q) : Poly q :=
  1 - squares q v - (1-mass q v)^2

def inputs (q : ℕ) (κ : ℚ) : Fin 8 → Poly q :=
  ![1 - .const κ - a q,
    1 - mass q (root q),
    gap q,
    -(gap q),
    rootDegree q (mass q (root q)) - rootDegree q (s q),
    1 - squares q (root q) - (1-a q)*(1-mass q (root q))^2 - rootDegree q (s q),
    -(z q),
    -(error q)]

def outputCount (q : ℕ) : ℕ := 3 + (q + (q + (q*q + (q*q + q))))

def outputs (q : ℕ) (κ ζ e : ℚ) : Fin (outputCount q) → Poly q :=
  Fin.append
    ![1-z q, 1-mass q (root q),
      rootDegree q (s q) - error q -
        (mixedAvailable q (root q) + (a q - .const (κ^2/32)) * (1-mass q (root q))^2)]
    (Fin.append (root q)
      (Fin.append (fun i => .const ζ * (1-mass q (root q))^2 -
        (rootAvailable q (root q) i - (rootDegree q (s q)-error q)))
        (Fin.append (fun ij : Fin (q*q) =>
          let pair := finProdFinEquiv.symm ij
          .const e * root q pair.2 * (1-mass q (root q)) -
            (rootAvailable q (root q) pair.1 - (rootDegree q (s q)-error q)))
          (Fin.append (fun ij : Fin (q*q) =>
            let pair := finProdFinEquiv.symm ij
            rootDegree q (s q) - (1-(1-z q)*(root q pair.1+root q pair.2))^2)
            (fun i => .const ζ * ((1-z q)*(1-mass q (root q)))^2 -
              (rootAvailable q (fun j => (1-z q)*root q j) i - rootDegree q (s q)))))))

@[simp] theorem eval_mass (q : ℕ) (v : Fin q → Poly q) (x : Fin (q+4) → ℝ) :
    (mass q v).evalReal x = ∑ i, (v i).evalReal x := by simp only [mass, evalReal_sumFin]

@[simp] theorem eval_squares (q : ℕ) (v : Fin q → Poly q) (x : Fin (q+4) → ℝ) :
    (squares q v).evalReal x = ∑ i, (v i).evalReal x ^ 2 := by
  simp only [squares, evalReal_sumFin, evalReal_pow]

@[simp] theorem eval_rootDegree (q : ℕ) (t : Poly q) (x : Fin (q+4) → ℝ) :
    (rootDegree q t).evalReal x = ternaryRootDegree q (t.evalReal x) := by
  simp only [rootDegree, evalReal_sub, evalReal_mul, evalReal_one, evalReal_const,
    evalReal_pow, Rat.cast_div, Rat.cast_sub, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat,
    ternaryRootDegree]
  ring

@[simp] theorem eval_gap (q : ℕ) (x : Fin (q+4) → ℝ) :
    (gap q).evalReal x = ternaryDegreeGap q ((a q).evalReal x) ((s q).evalReal x) := by
  simp only [gap, evalReal_sub, evalReal_mul, evalReal_one, evalReal_const, evalReal_pow,
    Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat, ternaryDegreeGap]
  ring

@[simp] theorem eval_rootAvailable (q : ℕ) (v : Fin q → Poly q) (i : Fin q)
    (x : Fin (q+4) → ℝ) :
    (rootAvailable q v i).evalReal x = rootLinkAvailable (fun j => (v j).evalReal x) i := by
  simp only [rootAvailable, evalReal_sub, evalReal_add, evalReal_mul, evalReal_one, evalReal_two,
    evalReal_pow, eval_squares, rootLinkAvailable]

@[simp] theorem eval_mixedAvailable (q : ℕ) (v : Fin q → Poly q) (x : Fin (q+4) → ℝ) :
    (mixedAvailable q v).evalReal x = dataLinkMixedAvailable (fun j => (v j).evalReal x) := by
  simp only [mixedAvailable, evalReal_sub, evalReal_one, evalReal_pow, eval_squares,
    eval_mass, dataLinkMixedAvailable]

theorem forall_append_values {α : Type*} {m n : ℕ} (P : α → Prop)
    (u : Fin m → α) (v : Fin n → α) :
    (∀ i, P (Fin.append u v i)) ↔ (∀ i, P (u i)) ∧ ∀ j, P (v j) := by
  rw [Fin.forall_fin_add (m := m) (n := n)]
  simp only [Fin.append_left, Fin.append_right]

theorem forall_fin_pair {q : ℕ} (P : Fin q → Fin q → Prop) :
    (∀ ij : Fin (q*q), P (finProdFinEquiv.symm ij).1 (finProdFinEquiv.symm ij).2) ↔
      ∀ i j, P i j := by
  constructor
  · intro h i j
    simpa only [Equiv.symm_apply_apply] using h (finProdFinEquiv (i,j))
  · intro h ij
    exact h _ _

end SingletonTransfer.TernaryPolynomial
