module

public import SingletonTransfer.Weighted.BlockVariance
public import SingletonTransfer.Weighted.LawDistance

/-!
# Empirical observation laws on reservoir blocks

Two-slot homogeneity bounds the expected distance between the actual
empirical distributions of two blocks. The alphabet occurs only as its
cardinality in the final estimate.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} [Fintype X] [Fintype A] {M : ℕ}

def observationIndicator (f : X → A) (a : A) (x : X) : ℝ :=
  if f x = a then 1 else 0

omit [Fintype X] [Fintype A] in
theorem observationIndicator_mem_Icc (f : X → A) (a : A) (x : X) :
    observationIndicator f a x ∈ Set.Icc (0 : ℝ) 1 := by
  unfold observationIndicator
  split_ifs <;> norm_num

def blockLaw (f : Fin M → X → A) (x : X) : A → ℝ :=
  Palette.pushWeight (fun i => f i x) (uniformFinWeight M)

omit [Fintype X] in
theorem isProbabilityWeight_blockLaw (f : Fin M → X → A) (hM : 0 < M) (x : X) :
    Palette.IsProbabilityWeight (blockLaw f x) :=
  (isProbabilityWeight_uniformFinWeight hM).pushWeight _

omit [Fintype X] [Fintype A] in
theorem blockLaw_eq_average (f : Fin M → X → A) (x : X) (a : A) :
    blockLaw f x a = blockAverage (fun i => observationIndicator (f i) a) x := by
  classical
  simp only [blockLaw, Palette.pushWeight, blockAverage, mean, observationIndicator,
    Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro i _
  by_cases h : f i x = a <;> simp only [h, ite_true, ite_false, mul_one, mul_zero]

theorem mean_lawDistance_blockLaw_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hM : 0 < M)
    (f g : Fin M → X → A) {b : A → ℝ} {η : ℝ}
    (hbη : ∀ a, 0 ≤ b a + η)
    (hff : ∀ a i j, i ≠ j →
      mean μ (fun x => observationIndicator (f i) a x * observationIndicator (f j) a x) ≤
        b a + η)
    (hgg : ∀ a i j, i ≠ j →
      mean μ (fun x => observationIndicator (g i) a x * observationIndicator (g j) a x) ≤
        b a + η)
    (hfg : ∀ a i j, b a - η ≤
      mean μ (fun x => observationIndicator (f i) a x * observationIndicator (g j) a x)) :
    mean μ (fun x => lawDistance (blockLaw f x) (blockLaw g x)) ≤
      (Fintype.card A : ℝ) * Real.sqrt (2 / (M : ℝ) + 4 * η) := by
  simp only [lawDistance, mean_sum, blockLaw_eq_average]
  calc
    _ ≤ ∑ _a : A, Real.sqrt (2 / (M : ℝ) + 4 * η) := by
      apply Finset.sum_le_sum
      intro a _
      exact mean_abs_blockAverage_sub_le hμ hM
        (fun i => observationIndicator (f i) a)
        (fun i => observationIndicator (g i) a)
        (fun i x => observationIndicator_mem_Icc _ _ _)
        (fun i x => observationIndicator_mem_Icc _ _ _)
        (hbη a) (hff a) (hgg a) (hfg a)
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

def observationPairLaw (μ : X → ℝ) (f g : X → A) : A × A → ℝ :=
  Palette.pushWeight (fun x => (f x, g x)) μ

omit [Fintype A] in
theorem mean_observationIndicator_mul (μ : X → ℝ) (f g : X → A) (a : A) :
    mean μ (fun x => observationIndicator f a x * observationIndicator g a x) =
      observationPairLaw μ f g (a,a) := by
  simp only [mean, observationIndicator, observationPairLaw, Palette.pushWeight,
    Finset.sum_filter, Prod.mk.injEq]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hf : f x = a <;> by_cases hg : g x = a <;>
    simp only [hf, hg, ite_true, ite_false, and_true, and_false,
      mul_one, mul_zero]

theorem abs_law_apply_sub_le_lawDistance (μ ν : A → ℝ) (a : A) :
    |μ a - ν a| ≤ lawDistance μ ν :=
  Finset.single_le_sum (fun x _ => abs_nonneg (μ x - ν x)) (Finset.mem_univ a)

/-- Actual closeness of all relevant two-slot laws is sufficient for the
reservoir comparison. No independence of observations is assumed. -/
theorem mean_lawDistance_blockLaw_le_of_pair_laws {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hM : 0 < M)
    (f g : Fin M → X → A) {p : A × A → ℝ}
    (hp : Palette.IsProbabilityWeight p) {η : ℝ} (hη : 0 ≤ η)
    (hff : ∀ i j, i ≠ j → lawDistance (observationPairLaw μ (f i) (f j)) p ≤ η)
    (hgg : ∀ i j, i ≠ j → lawDistance (observationPairLaw μ (g i) (g j)) p ≤ η)
    (hfg : ∀ i j, lawDistance (observationPairLaw μ (f i) (g j)) p ≤ η) :
    mean μ (fun x => lawDistance (blockLaw f x) (blockLaw g x)) ≤
      (Fintype.card A : ℝ) * Real.sqrt (2 / (M : ℝ) + 4 * η) := by
  apply mean_lawDistance_blockLaw_le hμ hM f g (b := fun a => p (a,a))
    (fun a => add_nonneg (hp.1 _) hη)
  · intro a i j hij
    rw [mean_observationIndicator_mul]
    have h := (abs_law_apply_sub_le_lawDistance
      (observationPairLaw μ (f i) (f j)) p (a,a)).trans (hff i j hij)
    linarith only [(abs_le.mp h).2]
  · intro a i j hij
    rw [mean_observationIndicator_mul]
    have h := (abs_law_apply_sub_le_lawDistance
      (observationPairLaw μ (g i) (g j)) p (a,a)).trans (hgg i j hij)
    linarith only [(abs_le.mp h).2]
  · intro a i j
    rw [mean_observationIndicator_mul]
    have h := (abs_law_apply_sub_le_lawDistance
      (observationPairLaw μ (f i) (g j)) p (a,a)).trans (hfg i j)
    linarith only [(abs_le.mp h).1]

end SingletonTransfer.WeightedKernel
