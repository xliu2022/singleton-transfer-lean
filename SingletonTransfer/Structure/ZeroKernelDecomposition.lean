module

public import SingletonTransfer.Structure.ZeroKernelBoxIntegral
public import SingletonTransfer.Structure.ZeroKernelAEClasses

/-!
# The zero-class decomposition theorem

This is the measure-theoretic content of the manuscript's zero-class lemma.
The assumptions are the actual integral conditional-negativity condition and
the usual measurability, symmetry and range conditions on the pair kernel.
Neither a partition approximation nor the desired decomposition is assumed.

The proof works on every finite measure space. In particular it does not use
atomlessness, countable generation, a spectral theorem or a constant row sum.
The last theorem also proves vanishing of a nonnegative completion kernel from
the defining conditional-integral identity.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Filter Set

universe u v
variable {X : Type u} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

/-- A bounded nonnegative symmetric integrally conditionally negative kernel
has countably many measurable, positive-measure, genuinely disjoint zero
classes, whose squares describe its zero set modulo the product null sets. -/
theorem zero_class_decomposition {K : X → X → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hneg : IntegralConditionallyNegative μ K)
    (hsym : ∀ x y, K x y = K y x)
    (hrange : ∀ x y, 0 ≤ K x y ∧ K x y ≤ 1) :
    ∃ (I : Type u) (_ : Countable I) (A : I → Set X),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) := by
  exact exists_zero_classes_of_ae_quasi_triangle K hK hsym
    (Eventually.of_forall fun x => Eventually.of_forall fun y => (hrange x y).1)
    (ae_quasi_triangle_of_integralConditionallyNegative hK hneg hsym hrange)

/-- If the actual conditional integral of a nonnegative completion kernel is
zero, that completion kernel vanishes almost surely. -/
theorem ae_completion_zero_of_pairKernel_zero
    {Y : Type v} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {W : (X × X) × Y → ℝ} {K : X → X → ℝ}
    (hW : Integrable W ((μ.prod μ).prod ν))
    (hWpos : ∀ᵐ p ∂((μ.prod μ).prod ν), 0 ≤ W p)
    (hmean : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∫ z, W ((x, y), z) ∂ν) = K x y) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 → ∀ᵐ z ∂ν, W ((x, y), z) = 0 := by
  have hint := Measure.ae_ae_of_ae_prod hW.prod_right_ae
  have hpos := Measure.ae_ae_of_ae_prod (Measure.ae_ae_of_ae_prod hWpos)
  filter_upwards [hint, hpos, hmean] with x hintx hposx hmeanx
  filter_upwards [hintx, hposx, hmeanx] with y hintxy hposxy hmeanxy
  intro hzero
  exact (integral_eq_zero_iff_of_nonneg_ae hposxy hintxy).mp (hmeanxy.trans hzero)

/-- Full zero-class statement, including the vanishing of the underlying
nonnegative kernel whenever its two exposed vertices lie in the same class.
The remaining coordinates are allowed to form any sigma-finite measure space. -/
theorem zero_class_decomposition_and_vanishing
    {Y : Type v} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    {W : (X × X) × Y → ℝ} {K : X → X → ℝ}
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hneg : IntegralConditionallyNegative μ K)
    (hsym : ∀ x y, K x y = K y x)
    (hrange : ∀ x y, 0 ≤ K x y ∧ K x y ≤ 1)
    (hW : Integrable W ((μ.prod μ).prod ν))
    (hWpos : ∀ᵐ p ∂((μ.prod μ).prod ν), 0 ≤ W p)
    (hmean : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, (∫ z, W ((x, y), z) ∂ν) = K x y) :
    ∃ (I : Type u) (_ : Countable I) (A : I → Set X),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂ν,
        (∃ i, x ∈ A i ∧ y ∈ A i) → W ((x, y), z) = 0) := by
  obtain ⟨I, hI, A, hA, hdisj, hrel⟩ := zero_class_decomposition hK hneg hsym hrange
  refine ⟨I, hI, A, hA, hdisj, hrel, ?_⟩
  have hzero := ae_completion_zero_of_pairKernel_zero hW hWpos hmean
  filter_upwards [hrel, hzero] with x hrelx hzerox
  filter_upwards [hrelx, hzerox] with y hrelxy hzeroxy
  by_cases hclass : ∃ i, x ∈ A i ∧ y ∈ A i
  · exact (hzeroxy (hrelxy.mpr hclass)).mono (fun _ hz _ => hz)
  · exact Eventually.of_forall (fun _ hz => (hclass hz).elim)

end SingletonTransfer.Structure.ZeroKernel
