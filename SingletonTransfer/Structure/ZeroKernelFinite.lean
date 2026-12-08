module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Zero classes of finite conditionally negative kernels

This file proves a finite-partition ingredient for the zero-class theorem.
A symmetric, nonnegative, conditionally negative matrix satisfies a squared
triangle inequality. Consequently its zero relation is transitive. No diagonal
normalization, spectral representation, or strict positivity of weights is used.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

/-- The actual finite bilinear form of a matrix. -/
def bilinear (K : X → X → ℝ) (f g : X → ℝ) : ℝ :=
  ∑ x, ∑ y, K x y * f x * g y

/-- Conditional negative semidefiniteness on vectors with total sum zero. -/
def ConditionallyNegative (K : X → X → ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, f x) = 0 → bilinear K f f ≤ 0

private def delta [DecidableEq X] (a : X) : X → ℝ :=
  fun x => if x = a then 1 else 0

private theorem sum_delta [DecidableEq X] (a : X) :
    (∑ x, delta a x) = 1 := by
  simp [delta]

private theorem bilinear_add_left (K : X → X → ℝ) (f g h : X → ℝ) :
    bilinear K (fun x => f x + g x) h = bilinear K f h + bilinear K g h := by
  simp only [bilinear, mul_add, add_mul, Finset.sum_add_distrib]

private theorem bilinear_add_right (K : X → X → ℝ) (f g h : X → ℝ) :
    bilinear K f (fun x => g x + h x) = bilinear K f g + bilinear K f h := by
  simp only [bilinear, mul_add, Finset.sum_add_distrib]

private theorem bilinear_smul_left (K : X → X → ℝ) (f g : X → ℝ) (a : ℝ) :
    bilinear K (fun x => a * f x) g = a * bilinear K f g := by
  simp only [bilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem bilinear_smul_right (K : X → X → ℝ) (f g : X → ℝ) (a : ℝ) :
    bilinear K f (fun x => a * g x) = a * bilinear K f g := by
  simp only [bilinear, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem bilinear_delta [DecidableEq X] (K : X → X → ℝ) (a b : X) :
    bilinear K (delta a) (delta b) = K a b := by
  simp [bilinear, delta, mul_ite]

/-- Three-point testing, valid also when the selected indices coincide. -/
theorem three_point_test {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (x y z : X) :
    K x x + 4 * K y y + K z z - 4 * K x y - 4 * K y z + 2 * K x z ≤ 0 := by
  classical
  let f : X → ℝ := fun a => delta x a + (-2) * delta y a + delta z a
  have hf : (∑ a, f a) = 0 := by
    norm_num [f, Finset.sum_add_distrib, ← Finset.mul_sum, sum_delta]
  have h := hneg f hf
  change bilinear K (fun a => (delta x a + (-2) * delta y a) + delta z a)
    (fun a => (delta x a + (-2) * delta y a) + delta z a) ≤ 0 at h
  simp only [bilinear_add_left, bilinear_add_right, bilinear_smul_left,
    bilinear_smul_right, bilinear_delta] at h
  rw [hsym y x, hsym z x, hsym z y] at h
  linarith

/-- A nonnegative conditionally negative kernel obeys a squared triangle bound.
The proof discards nonnegative diagonal terms before making any limiting argument. -/
theorem quasi_triangle {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) (x y z : X) :
    K x z ≤ 2 * K x y + 2 * K y z := by
  have h := three_point_test hneg hsym x y z
  have hxx := hpos x x
  have hyy := hpos y y
  have hzz := hpos z z
  linarith

/-- No zero diagonal is required in order to prove transitivity of zero pairs. -/
theorem zero_trans {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) {x y z : X}
    (hxy : K x y = 0) (hyz : K y z = 0) : K x z = 0 := by
  apply le_antisymm _ (hpos x z)
  simpa [hxy, hyz] using quasi_triangle hneg hsym hpos x y z

/-- Every endpoint of a zero pair has a zero diagonal entry. -/
theorem zero_self_of_zero {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) {x y : X} (hxy : K x y = 0) : K x x = 0 := by
  exact zero_trans hneg hsym hpos hxy ((hsym y x).trans hxy)

/-- The row-zero neighborhood of a point. -/
def zeroClass (K : X → X → ℝ) (x : X) : Set X := {y | K x y = 0}

/-- A zero class is a clique for the zero relation. -/
theorem zeroClass_square {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) {x y z : X}
    (hy : y ∈ zeroClass K x) (hz : z ∈ zeroClass K x) : K y z = 0 := by
  exact zero_trans hneg hsym hpos ((hsym y x).trans hy) hz

/-- Adjacent points have exactly the same zero neighborhood. -/
theorem zeroClass_eq_of_zero {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) {x y : X} (hxy : K x y = 0) :
    zeroClass K x = zeroClass K y := by
  ext z
  constructor
  · intro hxz
    exact zero_trans hneg hsym hpos ((hsym y x).trans hxy) hxz
  · intro hyz
    exact zero_trans hneg hsym hpos hxy hyz

/-- Intersecting zero neighborhoods coincide. -/
theorem zeroClass_eq_of_inter_nonempty {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) {x y : X}
    (h : (zeroClass K x ∩ zeroClass K y).Nonempty) :
    zeroClass K x = zeroClass K y := by
  obtain ⟨z, hxz, hyz⟩ := h
  apply zeroClass_eq_of_zero hneg hsym hpos
  exact zero_trans hneg hsym hpos hxz ((hsym z y).trans hyz)

/-- The zero relation is exactly the union of the squares of its nonempty classes. -/
theorem zero_iff_mem_common_class {K : X → X → ℝ}
    (hneg : ConditionallyNegative K) (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y) (x y : X) :
    K x y = 0 ↔ ∃ z, K z z = 0 ∧ x ∈ zeroClass K z ∧ y ∈ zeroClass K z := by
  constructor
  · intro hxy
    have hxx := zero_self_of_zero hneg hsym hpos hxy
    exact ⟨x, hxx, hxx, hxy⟩
  · rintro ⟨z, _, hx, hy⟩
    exact zeroClass_square hneg hsym hpos hx hy


/-- Conditional negative semidefiniteness with explicit positive cell masses. -/
def WeightedConditionallyNegative (μ : X → ℝ) (K : X → X → ℝ) : Prop :=
  ∀ f : X → ℝ, (∑ x, μ x * f x) = 0 →
    (∑ x, ∑ y, μ x * μ y * K x y * f x * f y) ≤ 0

/-- Positive partition masses can be absorbed into the test vector. -/
theorem conditionallyNegative_of_weighted {μ : X → ℝ} {K : X → X → ℝ}
    (hμ : ∀ x, μ x ≠ 0) (hneg : WeightedConditionallyNegative μ K) :
    ConditionallyNegative K := by
  intro f hf
  have hm : (∑ x, μ x * (f x / μ x)) = 0 := by
    simpa [mul_div_cancel₀, hμ] using hf
  have h := hneg (fun x => f x / μ x) hm
  have heq : (∑ x, ∑ y, μ x * μ y * K x y * (f x / μ x) * (f y / μ y)) =
      bilinear K f f := by
    unfold bilinear
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    field_simp [hμ x, hμ y]
  rwa [heq] at h

/-- The form used for a finite partition into cells of positive measure. -/
theorem weighted_quasi_triangle {μ : X → ℝ} {K : X → X → ℝ}
    (hμ : ∀ x, 0 < μ x) (hneg : WeightedConditionallyNegative μ K)
    (hsym : ∀ x y, K x y = K y x) (hpos : ∀ x y, 0 ≤ K x y)
    (x y z : X) : K x z ≤ 2 * K x y + 2 * K y z :=
  quasi_triangle (conditionallyNegative_of_weighted (fun x => ne_of_gt (hμ x)) hneg)
    hsym hpos x y z

end SingletonTransfer.Structure.ZeroKernel
