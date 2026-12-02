module

public import SingletonTransfer.Weighted.FiniteTransport
public import SingletonTransfer.Weighted.SymmetricMixing

/-!
# Mixing kernels on dense finite relations

This is the unconditional dense-relation kernel lemma from the manuscript.
The deficit Hall inequalities produce an actual nonnegative transport, which
is normalized and added to the scaled relation indicator. No transport or
spectral premise remains in either final existence theorem.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

/-- Dense row and column bounds supply the actual transport required by the
kernel construction. -/
theorem exists_deficit_transport {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (G : X → X → Prop)
    {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε)
    (hcolG : ∀ y, columnMass μ (missing G) y ≤ ε) :
    ∃ T : X → X → ℝ, (∀ x y, 0 ≤ T x y) ∧ Supported G T ∧
      (∀ x, (∑ y, T x y) = μ x * rowDeficit μ G ε x) ∧
      ∀ y, (∑ x, T x y) = μ y * columnDeficit μ G ε y := by
  have hε1 : ε ≤ 1 := by linarith
  apply exists_transport_of_hall G
  · intro x
    exact mul_nonneg (hμ.1 x)
      (hε.le.trans (rowDeficit_bounds hμ.1 G hε.le hε1 hrowG x).1)
  · intro y
    exact mul_nonneg (hμ.1 y)
      (hε.le.trans (columnDeficit_bounds hμ.1 G hε.le hε1 hcolG y).1)
  · exact deficit_total_eq μ G ε
  · exact dense_deficit_hall hμ G hε hε3 hrowG hcolG

/-- The manuscript's mixing-kernel lemma: a nonnegative kernel supported on
the relation, doubly stochastic relative to μ, with mean-zero L² bound 3ε. -/
theorem exists_mixingKernel {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hμpos : ∀ x, 0 < μ x)
    (G : X → X → Prop) {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε)
    (hcolG : ∀ y, columnMass μ (missing G) y ≤ ε) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic μ K ∧ MeanZeroBound μ K (3 * ε) := by
  obtain ⟨T, hT, hTG, hrowT, hcolT⟩ :=
    exists_deficit_transport hμ G hε hε3 hrowG hcolG
  exact exists_mixingKernel_of_transport hμ hμpos G hε.le (by linarith)
    hrowG hcolG T hT hTG hrowT hcolT

/-- On a symmetric relation the kernel can be chosen symmetric. The column
missing-mass bound follows from the row bound. -/
theorem exists_symmetric_mixingKernel {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hμpos : ∀ x, 0 < μ x)
    (G : X → X → Prop) (hG : Std.Symm G)
    {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic μ K ∧ MeanZeroBound μ K (3 * ε) ∧
      ∀ x y, K x y = K y x := by
  have hcolG (y : X) : columnMass μ (missing G) y ≤ ε := by
    rw [← rowMass_missing_eq_columnMass μ hG]
    exact hrowG y
  obtain ⟨T, hT, hTG, hrowT, hcolT⟩ :=
    exists_deficit_transport hμ G hε hε3 hrowG hcolG
  exact exists_symmetric_mixingKernel_of_transport hμ hμpos G hG hε.le (by linarith)
    hrowG T hT hTG hrowT hcolT

/-- The symmetric kernel also satisfies the explicit weighted pairing identity
expressing self-adjointness. -/
theorem exists_selfAdjoint_mixingKernel {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hμpos : ∀ x, 0 < μ x)
    (G : X → X → Prop) (hG : Std.Symm G)
    {ε : ℝ} (hε : 0 < ε) (hε3 : ε ≤ 1 / 3)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic μ K ∧ MeanZeroBound μ K (3 * ε) ∧
      ∀ f g : X → ℝ, mean μ (fun x => f x * apply μ K g x) =
        mean μ (fun x => g x * apply μ K f x) := by
  obtain ⟨K, hK, hKG, hDS, hB, hsym⟩ :=
    exists_symmetric_mixingKernel hμ hμpos G hG hε hε3 hrowG
  exact ⟨K, hK, hKG, hDS, hB, mean_mul_apply_eq_of_symmetric μ hsym⟩

end SingletonTransfer.WeightedKernel
