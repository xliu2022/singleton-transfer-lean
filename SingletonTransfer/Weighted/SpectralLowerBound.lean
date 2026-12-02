module

public import SingletonTransfer.Weighted.HigherLevels

/-!
# The first-level lower bound for an independent set

The product operator preserves constants, coordinate functions, and the
orthogonal complement of their span. Expanding the actual bilinear form
along these three pieces gives the first-level estimate used by the heavy
section argument. Symmetry of the kernels is not required.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v

section Inner

variable {A : Type u} [Fintype A]

private theorem inner_const_right (μ f : A → ℝ) (c : ℝ) :
    inner μ f (fun _ => c) = c * mean μ f := by
  rw [inner_comm]
  exact inner_const_left μ f c

/-- A squared operator estimate controls the negative part of its quadratic form. -/
theorem inner_apply_lower_bound {μ : A → ℝ} {K : A → A → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (f : A → ℝ) {c : ℝ} (hc : 0 ≤ c)
    (hbound : normSq μ (apply μ K f) ≤ c ^ 2 * normSq μ f) :
    -(c * normSq μ f) ≤ inner μ f (apply μ K f) := by
  have hv := normSq_nonneg hμ f
  have hs : inner μ f (apply μ K f) ^ 2 ≤ (c * normSq μ f) ^ 2 := by
    calc
      inner μ f (apply μ K f) ^ 2 ≤ normSq μ f * normSq μ (apply μ K f) :=
        inner_sq_le hμ f (apply μ K f)
      _ ≤ normSq μ f * (c ^ 2 * normSq μ f) := mul_le_mul_of_nonneg_left hbound hv
      _ = (c * normSq μ f) ^ 2 := by ring
  exact (abs_le_of_sq_le_sq' hs (mul_nonneg hc hv)).1

end Inner

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]

theorem apply_firstLevelSum {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ}
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (f : (∀ i, X i) → ℝ) (x : ∀ i, X i) :
    apply (piWeight μ) (piKernel K) (firstLevelSum μ f) x =
      ∑ i, apply (μ i) (K i) (firstLevel μ f i) (x i) := by
  unfold firstLevelSum
  rw [apply_sum]
  exact Finset.sum_congr rfl fun i _ => apply_pi_coordinate_lift hK i _ x

theorem coordinateMean_apply_higherPart {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (f : (∀ i, X i) → ℝ) (i : ι) (a : X i) :
    coordinateMean μ (apply (piWeight μ) (piKernel K) (higherPart μ f)) i a = 0 := by
  rw [coordinateMean_apply_pi hμ hK]
  simp only [apply, coordinateMean_higherPart hμ, mul_zero, Finset.sum_const_zero]

theorem inner_higherPart_apply_firstLevelSum {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (f : (∀ i, X i) → ℝ) :
    inner (piWeight μ) (higherPart μ f)
      (apply (piWeight μ) (piKernel K) (firstLevelSum μ f)) = 0 := by
  have he : apply (piWeight μ) (piKernel K) (firstLevelSum μ f) =
      fun x => ∑ i, apply (μ i) (K i) (firstLevel μ f i) (x i) :=
    funext (apply_firstLevelSum hK f)
  rw [he, inner_sum_right]
  simp_rw [inner_higherPart_coordinate_lift hμ]
  exact Finset.sum_const_zero

theorem inner_firstLevelSum_apply_higherPart {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (f : (∀ i, X i) → ℝ) :
    inner (piWeight μ) (firstLevelSum μ f)
      (apply (piWeight μ) (piKernel K) (higherPart μ f)) = 0 := by
  rw [inner_comm]
  unfold firstLevelSum
  rw [inner_sum_right]
  apply Finset.sum_eq_zero
  intro i _
  rw [inner_coordinateMean hμ]
  simp only [inner, coordinateMean_apply_higherPart hμ hK, mul_zero, zero_mul,
    Finset.sum_const_zero]

/-- The constant, first, and higher parts have no mixed terms even for a
nonsymmetric product kernel. -/
theorem inner_apply_firstLevel_decomposition {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) (f : (∀ i, X i) → ℝ) :
    inner (piWeight μ) f (apply (piWeight μ) (piKernel K) f) =
      (mean (piWeight μ) f) ^ 2 +
        inner (piWeight μ) (firstLevelSum μ f)
          (apply (piWeight μ) (piKernel K) (firstLevelSum μ f)) +
        inner (piWeight μ) (higherPart μ f)
          (apply (piWeight μ) (piKernel K) (higherPart μ f)) := by
  let w := piWeight μ
  let T := piKernel K
  let a := mean w f
  let g := firstLevelSum μ f
  let h := higherPart μ f
  have hw := isProbabilityWeight_pi hμ
  have hT := DoublyStochastic.pi hK
  have hg : mean w g = 0 := mean_firstLevelSum hμ f
  have hh : mean w h = 0 := mean_higherPart hμ f
  have hconst : mean w (fun _ => a) = a := mean_const hw a
  have hTg : mean w (apply w T g) = 0 := (hT.mean_apply g).trans hg
  have hTh : mean w (apply w T h) = 0 := (hT.mean_apply h).trans hh
  have hgh : inner w g (apply w T h) = 0 := inner_firstLevelSum_apply_higherPart hμ hK f
  have hhg : inner w h (apply w T g) = 0 := inner_higherPart_apply_firstLevelSum hμ hK f
  have hd : f = fun x => (a + g x) + h x := eq_mean_add_firstLevelSum_add_higherPart μ f
  have ht : apply w T f = fun x => (a + apply w T g x) + apply w T h x := by
    funext x
    conv_lhs => rw [hd]
    rw [apply_add, apply_add, hT.apply_const]
  change inner w f (apply w T f) = a ^ 2 + inner w g (apply w T g) + inner w h (apply w T h)
  calc
    inner w f (apply w T f) =
        inner w (fun x => (a + g x) + h x)
          (fun x => (a + apply w T g x) + apply w T h x) := by rw [ht, hd]
    _ = _ := by
      simp only [inner_add_left, inner_add_right, inner_const_left, inner_const_right,
        mean_add, hconst, hg, hh, hTg, hTh, hgh, hhg]
      ring

/-- Independence forces substantial mass in the first coordinate level. -/
theorem independent_spectral_lower_bound {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) (hρ0 : 0 ≤ ρ)
    (F : Finset (∀ i, X i))
    (hind : ∀ x ∈ F, ∀ y ∈ F, piKernel K x y = 0) :
    (mass (piWeight μ) F) ^ 2 ≤
      ρ * normSq (piWeight μ) (firstLevelSum μ (indicator F)) + ρ ^ 2 * mass (piWeight μ) F := by
  have hw := isProbabilityWeight_pi hμ
  have hfirst := inner_apply_lower_bound hw.1 (firstLevelSum μ (indicator F)) hρ0
    (meanZeroBound_pi hμ hK hKpos hρ _ (mean_firstLevelSum hμ (indicator F)))
  have hhigherBound :
      normSq (piWeight μ) (apply (piWeight μ) (piKernel K) (higherPart μ (indicator F))) ≤
        (ρ ^ 2) ^ 2 * normSq (piWeight μ) (higherPart μ (indicator F)) := by
    simpa only [← pow_mul] using higherPart_bound hμ hK hKpos hρ (indicator F)
  have hhigher := inner_apply_lower_bound hw.1 (higherPart μ (indicator F))
    (sq_nonneg ρ) hhigherBound
  have hzero := inner_apply_firstLevel_decomposition hμ hK (indicator F)
  rw [inner_indicator_apply_eq_zero F F hind, mean_indicator] at hzero
  have hnorm : normSq (piWeight μ) (indicator F) = mass (piWeight μ) F := by
    change mean (piWeight μ) (fun x => (indicator F x) ^ 2) = _
    simp_rw [indicator_sq]
    exact mean_indicator _ _
  have hdecomp := normSq_firstLevel_decomposition hμ (indicator F)
  rw [hnorm, mean_indicator] at hdecomp
  have hH : normSq (piWeight μ) (higherPart μ (indicator F)) ≤ mass (piWeight μ) F := by
    have hW := normSq_nonneg hw.1 (firstLevelSum μ (indicator F))
    nlinarith only [hdecomp, hW, sq_nonneg (mass (piWeight μ) F)]
  have hbase : (mass (piWeight μ) F) ^ 2 ≤
      ρ * normSq (piWeight μ) (firstLevelSum μ (indicator F)) +
        ρ ^ 2 * normSq (piWeight μ) (higherPart μ (indicator F)) := by
    linarith only [hzero, hfirst, hhigher]
  exact hbase.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hH (sq_nonneg ρ)))

end SingletonTransfer.WeightedKernel
