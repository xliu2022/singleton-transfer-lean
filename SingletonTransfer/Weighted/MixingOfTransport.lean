module

public import SingletonTransfer.Weighted.DenseRelation
public import Mathlib.Tactic.FieldSimp

/-!
# Completing a dense relation when a deficit transport is supplied

The finite transport is an explicit hypothesis of the final theorem in this
file. Its normalization, the supported doubly stochastic kernel, and the
`3 * ε` mean-zero bound are all proved. Transport existence from the weighted
Hall inequalities remains a separate step of the manuscript's kernel lemma.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u
variable {X : Type u} [Fintype X]

noncomputable def completedKernel (G : X → X → Prop) (ε : ℝ)
    (A : X → X → ℝ) (x y : X) : ℝ := (1 - ε) * allowed G x y + A x y

omit [Fintype X] in
theorem completedKernel_nonneg (G : X → X → Prop) {ε : ℝ} (hε : ε ≤ 1)
    {A : X → X → ℝ} (hA : ∀ x y, 0 ≤ A x y) (x y : X) :
    0 ≤ completedKernel G ε A x y :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr hε) (allowed_nonneg G x y)) (hA x y)

omit [Fintype X] in
theorem completedKernel_supported (G : X → X → Prop) (ε : ℝ)
    {A : X → X → ℝ} (hA : Supported G A) : Supported G (completedKernel G ε A) := by
  classical
  intro x y hxy
  simp [completedKernel, allowed, hxy, hA x y hxy]

theorem completedKernel_doublyStochastic {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (G : X → X → Prop) (ε : ℝ)
    {A : X → X → ℝ}
    (hrow : ∀ x, rowMass μ A x = rowDeficit μ G ε x)
    (hcol : ∀ y, columnMass μ A y = columnDeficit μ G ε y) :
    DoublyStochastic μ (completedKernel G ε A) := by
  constructor
  · intro x
    calc
      rowMass μ (completedKernel G ε A) x =
          (1 - ε) * rowMass μ (allowed G) x + rowMass μ A x := by
        simp only [rowMass, completedKernel, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro y _
        ring
      _ = 1 := by rw [rowMass_allowed G hμ, hrow]; unfold rowDeficit; ring
  · intro y
    calc
      columnMass μ (completedKernel G ε A) y =
          (1 - ε) * columnMass μ (allowed G) y + columnMass μ A y := by
        simp only [columnMass, completedKernel, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl
        intro x _
        ring
      _ = 1 := by rw [columnMass_allowed G hμ, hcol]; unfold columnDeficit; ring

theorem apply_allowed (μ : X → ℝ) (G : X → X → Prop) (f : X → ℝ) (x : X) :
    apply μ (allowed G) f x = mean μ f - apply μ (missing G) f x := by
  classical
  have h : apply μ (allowed G) f x + apply μ (missing G) f x = mean μ f := by
    simp only [apply, mean, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : G x y <;> simp [allowed, missing, hxy]
  linarith

theorem apply_completedKernel_of_mean_zero (μ : X → ℝ) (G : X → X → Prop)
    (ε : ℝ) (A : X → X → ℝ) {f : X → ℝ} (hf : mean μ f = 0) (x : X) :
    apply μ (completedKernel G ε A) f x =
      -(1 - ε) * apply μ (missing G) f x + apply μ A f x := by
  calc
    apply μ (completedKernel G ε A) f x =
        (1 - ε) * apply μ (allowed G) f x + apply μ A f x := by
      simp only [apply, completedKernel, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = _ := by rw [apply_allowed, hf]; ring

/-- The Schur bounds for the missing relation and the supplied deficit kernel
give the manuscript's mean-zero constant `3 * ε`. -/
theorem completedKernel_meanZeroBound {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (G : X → X → Prop)
    {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε)
    (hcolG : ∀ y, columnMass μ (missing G) y ≤ ε)
    {A : X → X → ℝ} (hA : ∀ x y, 0 ≤ A x y)
    (hrowA : ∀ x, rowMass μ A x = rowDeficit μ G ε x)
    (hcolA : ∀ y, columnMass μ A y = columnDeficit μ G ε y) :
    MeanZeroBound μ (completedKernel G ε A) (3 * ε) := by
  intro f hf
  have hB := schur_bound hμ.1 (missing_nonneg G) hε hrowG hcolG f
  have hA' := schur_bound hμ.1 hA (show 0 ≤ 2 * ε by positivity)
    (fun x => by rw [hrowA]; exact (rowDeficit_bounds hμ.1 G hε hε1 hrowG x).2)
    (fun y => by rw [hcolA]; exact (columnDeficit_bounds hμ.1 G hε hε1 hcolG y).2) f
  have hu : normSq μ (fun x => -(1 - ε) * apply μ (missing G) f x) ≤
      ε ^ 2 * normSq μ f := by
    rw [normSq_smul]
    have hc : (-(1 - ε)) ^ 2 ≤ 1 := by nlinarith
    have hn := normSq_nonneg hμ.1 (apply μ (missing G) f)
    have hh := mul_le_mul_of_nonneg_right hc hn
    calc
      (-(1 - ε)) ^ 2 * normSq μ (apply μ (missing G) f) ≤
          normSq μ (apply μ (missing G) f) := by simpa using hh
      _ ≤ ε ^ 2 * normSq μ f := by simpa [pow_two, mul_assoc] using hB
  have hsplit : apply μ (completedKernel G ε A) f =
      fun x => -(1 - ε) * apply μ (missing G) f x + apply μ A f x :=
    funext (apply_completedKernel_of_mean_zero μ G ε A hf)
  rw [hsplit]
  have hsum := normSq_add_le hμ.1
    (fun x => -(1 - ε) * apply μ (missing G) f x) (apply μ A f)
  nlinarith

/-- Express an ordinary nonnegative transport matrix as a kernel relative to
the product of the strictly positive vertex weights. -/
noncomputable def normalizeTransport (μ : X → ℝ) (T : X → X → ℝ) (x y : X) : ℝ :=
  T x y / (μ x * μ y)

omit [Fintype X] in
theorem normalizeTransport_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    {T : X → X → ℝ} (hT : ∀ x y, 0 ≤ T x y) (x y : X) :
    0 ≤ normalizeTransport μ T x y :=
  div_nonneg (hT x y) (mul_nonneg (hμ x).le (hμ y).le)

omit [Fintype X] in
theorem normalizeTransport_supported (μ : X → ℝ) (G : X → X → Prop)
    {T : X → X → ℝ} (hT : Supported G T) : Supported G (normalizeTransport μ T) := by
  intro x y hxy
  simp [normalizeTransport, hT x y hxy]

theorem rowMass_normalizeTransport {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (T : X → X → ℝ) (x : X) :
    rowMass μ (normalizeTransport μ T) x = (∑ y, T x y) / μ x := by
  unfold rowMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro y _
  unfold normalizeTransport
  field_simp [(hμ x).ne', (hμ y).ne']

theorem columnMass_normalizeTransport {μ : X → ℝ} (hμ : ∀ x, 0 < μ x)
    (T : X → X → ℝ) (y : X) :
    columnMass μ (normalizeTransport μ T) y = (∑ x, T x y) / μ y := by
  unfold columnMass
  simp only [div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  unfold normalizeTransport
  field_simp [(hμ x).ne', (hμ y).ne']

/-- The final kernel construction with an explicit transport premise. The
transport existence step is not included in this theorem. -/
theorem exists_mixingKernel_of_transport {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hμpos : ∀ x, 0 < μ x)
    (G : X → X → Prop) {ε : ℝ} (hε : 0 ≤ ε) (hε1 : ε ≤ 1)
    (hrowG : ∀ x, rowMass μ (missing G) x ≤ ε)
    (hcolG : ∀ y, columnMass μ (missing G) y ≤ ε)
    (T : X → X → ℝ) (hT : ∀ x y, 0 ≤ T x y) (hTG : Supported G T)
    (hrowT : ∀ x, (∑ y, T x y) = μ x * rowDeficit μ G ε x)
    (hcolT : ∀ y, (∑ x, T x y) = μ y * columnDeficit μ G ε y) :
    ∃ K : X → X → ℝ, (∀ x y, 0 ≤ K x y) ∧ Supported G K ∧
      DoublyStochastic μ K ∧ MeanZeroBound μ K (3 * ε) := by
  let A := normalizeTransport μ T
  have hA := normalizeTransport_nonneg hμpos hT
  have hr (x : X) : rowMass μ A x = rowDeficit μ G ε x := by
    rw [rowMass_normalizeTransport hμpos, hrowT]
    exact mul_div_cancel_left₀ _ (hμpos x).ne'
  have hc (y : X) : columnMass μ A y = columnDeficit μ G ε y := by
    rw [columnMass_normalizeTransport hμpos, hcolT]
    exact mul_div_cancel_left₀ _ (hμpos y).ne'
  exact ⟨completedKernel G ε A, completedKernel_nonneg G hε1 hA,
    completedKernel_supported G ε (normalizeTransport_supported μ G hTG),
    completedKernel_doublyStochastic hμ G ε hr hc,
    completedKernel_meanZeroBound hμ G hε hε1 hrowG hcolG hA hr hc⟩

end SingletonTransfer.WeightedKernel
