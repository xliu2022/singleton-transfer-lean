module

public import SingletonTransfer.Weighted.MixingOfTransport

/-!
# Symmetric mixing kernels from an explicit deficit transport

For a symmetric relation, average a transport with its transpose before
normalizing. The resulting kernel is symmetric and satisfies the same Schur
bound. As in `MixingOfTransport`, transport existence is an explicit premise.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

omit [Fintype X] in
theorem allowed_symmetric {G : X → X → Prop} (hG : Std.Symm G) (x y : X) :
    allowed G x y = allowed G y x := by
  classical
  have he : G x y ↔ G y x := ⟨hG.symm x y, hG.symm y x⟩
  simp only [allowed, he]

omit [Fintype X] in
theorem missing_symmetric {G : X → X → Prop} (hG : Std.Symm G) (x y : X) :
    missing G x y = missing G y x := by
  classical
  have he : G x y ↔ G y x := ⟨hG.symm x y, hG.symm y x⟩
  simp only [missing, he]

theorem rowMass_missing_eq_columnMass (μ : X → ℝ) {G : X → X → Prop}
    (hG : Std.Symm G) (x : X) :
    rowMass μ (missing G) x = columnMass μ (missing G) x := by
  unfold rowMass columnMass
  apply Finset.sum_congr rfl
  intro y _
  rw [missing_symmetric hG x y]

theorem rowDeficit_eq_columnDeficit (μ : X → ℝ) {G : X → X → Prop}
    (hG : Std.Symm G) (ε : ℝ) (x : X) :
    rowDeficit μ G ε x = columnDeficit μ G ε x := by
  simp only [rowDeficit, columnDeficit, rowMass_missing_eq_columnMass μ hG]

noncomputable def symmetrizeTransport (T : X → X → ℝ) (x y : X) : ℝ := (T x y + T y x) / 2

omit [Fintype X] in
theorem symmetrizeTransport_nonneg {T : X → X → ℝ} (hT : ∀ x y, 0 ≤ T x y)
    (x y : X) : 0 ≤ symmetrizeTransport T x y :=
  div_nonneg (add_nonneg (hT x y) (hT y x)) (by norm_num)

omit [Fintype X] in
theorem symmetrizeTransport_symmetric (T : X → X → ℝ) (x y : X) :
    symmetrizeTransport T x y = symmetrizeTransport T y x := by
  simp only [symmetrizeTransport, add_comm]

omit [Fintype X] in
theorem symmetrizeTransport_supported {G : X → X → Prop} (hG : Std.Symm G)
    {T : X → X → ℝ} (hT : Supported G T) : Supported G (symmetrizeTransport T) := by
  intro x y hxy
  have hyx : ¬ G y x := fun h => hxy (hG.symm y x h)
  simp [symmetrizeTransport, hT x y hxy, hT y x hyx]

theorem rowSum_symmetrizeTransport (T : X → X → ℝ) (x : X) :
    (∑ y, symmetrizeTransport T x y) = ((∑ y, T x y) + ∑ y, T y x) / 2 := by
  simp only [symmetrizeTransport, div_eq_mul_inv, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]

theorem columnSum_symmetrizeTransport (T : X → X → ℝ) (y : X) :
    (∑ x, symmetrizeTransport T x y) = ((∑ x, T x y) + ∑ x, T y x) / 2 := by
  simp only [symmetrizeTransport, div_eq_mul_inv, add_mul,
    Finset.sum_add_distrib, Finset.sum_mul]

omit [Fintype X] in
theorem normalizeTransport_symmetric (μ : X → ℝ) {T : X → X → ℝ}
    (hT : ∀ x y, T x y = T y x) (x y : X) :
    normalizeTransport μ T x y = normalizeTransport μ T y x := by
  simp only [normalizeTransport, hT x y, mul_comm (μ x) (μ y)]

omit [Fintype X] in
theorem completedKernel_symmetric {G : X → X → Prop} (hG : Std.Symm G)
    (ε : ℝ) {A : X → X → ℝ} (hA : ∀ x y, A x y = A y x) (x y : X) :
    completedKernel G ε A x y = completedKernel G ε A y x := by
  simp only [completedKernel, allowed_symmetric hG x y, hA x y]

/-- The finite weighted pairing identity for a symmetric kernel. -/
theorem mean_mul_apply_eq_of_symmetric (μ : X → ℝ) {K : X → X → ℝ}
    (hK : ∀ x y, K x y = K y x) (f g : X → ℝ) :
    mean μ (fun x => f x * apply μ K g x) =
      mean μ (fun x => g x * apply μ K f x) := by
  simp only [mean, apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  rw [hK x y]
  ring

/-- A symmetric supported mixing kernel, conditional only on a concrete
deficit transport. The missing-column bound follows from symmetry. -/
theorem exists_symmetric_mixingKernel_of_transport {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hμpos : ∀ x, 0 < μ x)
    (G : X → X → Prop) (hG : Std.Symm G)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε)
    (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hTG : Supported G T)
    (hrowT : ∀ x, (∑ y, T x y) = μ x * rowDeficit μ G ε x)
    (hcolT : ∀ y, (∑ x, T x y) = μ y * columnDeficit μ G ε y) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic μ K ∧ MeanZeroBound μ K (3 * ε) ∧
      ∀ x y, K x y = K y x := by
  have hcolG (y : X) : columnMass μ (missing G) y ≤ ε := by
    rw [← rowMass_missing_eq_columnMass μ hG]
    exact hrowG y
  let S := symmetrizeTransport T
  have hrS (x : X) : (∑ y, S x y) = μ x * rowDeficit μ G ε x := by
    rw [rowSum_symmetrizeTransport, hrowT, hcolT,
      ← rowDeficit_eq_columnDeficit μ hG]
    ring
  have hcS (y : X) : (∑ x, S x y) = μ y * columnDeficit μ G ε y := by
    rw [columnSum_symmetrizeTransport, hrowT, hcolT,
      rowDeficit_eq_columnDeficit μ hG]
    ring
  let A := normalizeTransport μ S
  have hA := normalizeTransport_nonneg hμpos (symmetrizeTransport_nonneg hT)
  have hrA (x : X) : rowMass μ A x = rowDeficit μ G ε x := by
    rw [rowMass_normalizeTransport hμpos, hrS]
    exact mul_div_cancel_left₀ _ (hμpos x).ne'
  have hcA (y : X) : columnMass μ A y = columnDeficit μ G ε y := by
    rw [columnMass_normalizeTransport hμpos, hcS]
    exact mul_div_cancel_left₀ _ (hμpos y).ne'
  exact ⟨completedKernel G ε A, completedKernel_nonneg G hε1 hA,
    completedKernel_supported G ε
      (normalizeTransport_supported μ G (symmetrizeTransport_supported hG hTG)),
    completedKernel_doublyStochastic hμ G ε hrA hcA,
    completedKernel_meanZeroBound hμ G hε hε1 hrowG hcolG hA hrA hcA,
    completedKernel_symmetric hG ε
      (normalizeTransport_symmetric μ (symmetrizeTransport_symmetric T))⟩

end SingletonTransfer.WeightedKernel
