module

public import SingletonTransfer.Structure.ZeroKernelFinite
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Almost-everywhere limits of finite negative kernels

The finite matrix inequality is stable under almost-everywhere convergence.
This file isolates that passage without making a pointwise assertion about a
measure-zero diagonal. Construction of the finite partition averages is a
separate theorem, not assumed to have been proved here.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Filter
open scoped Topology

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- Quasi-triangle inequalities pass to a nested a.e. limit. -/
theorem ae_quasi_triangle_of_ae_tendsto
    {K : X → X → ℝ} {Kn : ℕ → X → X → ℝ}
    (htriangle : ∀ n x y z, Kn n x z ≤ 2 * Kn n x y + 2 * Kn n y z)
    (hlim : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      Tendsto (fun n => Kn n x y) atTop (𝓝 (K x y))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      K x z ≤ 2 * K x y + 2 * K y z := by
  filter_upwards [hlim] with x hx
  filter_upwards [hlim, hx] with y hy hxy
  filter_upwards [hx, hy] with z hxz hyz
  exact le_of_tendsto_of_tendsto' hxz
    ((tendsto_const_nhds.mul hxy).add (tendsto_const_nhds.mul hyz))
    (fun n => htriangle n x y z)

/-- Nonnegativity passes to the same a.e. limit. -/
theorem ae_nonneg_of_ae_tendsto
    {K : X → X → ℝ} {Kn : ℕ → X → X → ℝ}
    (hpos : ∀ n x y, 0 ≤ Kn n x y)
    (hlim : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      Tendsto (fun n => Kn n x y) atTop (𝓝 (K x y))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ K x y := by
  filter_upwards [hlim] with x hx
  filter_upwards [hx] with y hxy
  exact le_of_tendsto_of_tendsto' tendsto_const_nhds hxy (fun n => hpos n x y)

/-- A nonnegative a.e. quasi-triangle kernel has an a.e. transitive zero relation. -/
theorem ae_zero_trans_of_ae_quasi_triangle {K : X → X → ℝ}
    (hpos : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ K x y)
    (htriangle : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      K x z ≤ 2 * K x y + 2 * K y z) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      K x y = 0 → K y z = 0 → K x z = 0 := by
  filter_upwards [hpos, htriangle] with x hx htx
  filter_upwards [htx] with y htxy
  filter_upwards [hx, htxy] with z hxz hxyz
  intro hxy hyz
  exact le_antisymm (by simpa [hxy, hyz] using hxyz) hxz

/-- Pullbacks of finite nonnegative symmetric CNSD matrices retain the
quasi-triangle inequality when their matrix entries converge a.e. -/
theorem ae_quasi_triangle_of_finite_approximations
    (m : ℕ → ℕ) (cell : ∀ n, X → Fin (m n))
    (A : ∀ n, Fin (m n) → Fin (m n) → ℝ) {K : X → X → ℝ}
    (hneg : ∀ n, ConditionallyNegative (A n))
    (hsym : ∀ n i j, A n i j = A n j i)
    (hpos : ∀ n i j, 0 ≤ A n i j)
    (hlim : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      Tendsto (fun n => A n (cell n x) (cell n y)) atTop (𝓝 (K x y))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      K x z ≤ 2 * K x y + 2 * K y z := by
  apply ae_quasi_triangle_of_ae_tendsto _ hlim
  intro n x y z
  exact quasi_triangle (hneg n) (hsym n) (hpos n) (cell n x) (cell n y) (cell n z)

/-- The resulting zero relation is a.e. transitive. -/
theorem ae_zero_trans_of_finite_approximations
    (m : ℕ → ℕ) (cell : ∀ n, X → Fin (m n))
    (A : ∀ n, Fin (m n) → Fin (m n) → ℝ) {K : X → X → ℝ}
    (hneg : ∀ n, ConditionallyNegative (A n))
    (hsym : ∀ n i j, A n i j = A n j i)
    (hpos : ∀ n i j, 0 ≤ A n i j)
    (hlim : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      Tendsto (fun n => A n (cell n x) (cell n y)) atTop (𝓝 (K x y))) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      K x y = 0 → K y z = 0 → K x z = 0 := by
  apply ae_zero_trans_of_ae_quasi_triangle
  · exact ae_nonneg_of_ae_tendsto
      (fun n x y => hpos n (cell n x) (cell n y)) hlim
  · exact ae_quasi_triangle_of_finite_approximations m cell A hneg hsym hpos hlim

end SingletonTransfer.Structure.ZeroKernel
