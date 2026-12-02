module

public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.EmpiricalSampling
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Empirical block averages under homogeneous two-slot laws

The second moment estimate uses the actual finite averages. Diagonal
sample positions cost `1/M` in each block; all remaining terms are
controlled by the specified two-slot expectations.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

section FiniteMeans

variable {X : Type u} {I : Type v} {J : Type w}
  [Fintype X] [Fintype I] [Fintype J]

theorem mean_product_means (μ : X → ℝ) (ν : I → ℝ) (ξ : J → ℝ)
    (f : I → X → ℝ) (g : J → X → ℝ) :
    mean μ (fun x => mean ν (fun i => f i x) * mean ξ (fun j => g j x)) =
      mean ν (fun i => mean ξ (fun j => mean μ (fun x => f i x * g j x))) := by
  have hpoint (x : X) :
      mean ν (fun i => f i x) * mean ξ (fun j => g j x) =
        mean ν (fun i => mean ξ (fun j => f i x * g j x)) := by
    simp_rw [mean_const_mul]
    exact (mean_mul_const ν (fun i => f i x) _).symm
  simp_rw [hpoint]
  rw [mean_swap]
  apply congrArg (mean ν)
  funext i
  exact mean_swap μ ξ (fun x j => f i x * g j x)

theorem mean_abs_le_sqrt_mean_sq {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (f : X → ℝ) :
    mean μ (fun x => |f x|) ≤ Real.sqrt (mean μ (fun x => (f x) ^ 2)) := by
  have h := pow_mean_le_mean_pow hμ (fun x => |f x|) (fun x => abs_nonneg _) 2
  simp only [sq_abs] at h
  have hsq : 0 ≤ mean μ (fun x => (f x) ^ 2) :=
    mean_nonneg hμ.1 (fun x => sq_nonneg _)
  have hroot := Real.sq_sqrt hsq
  have hm := mean_nonneg hμ.1 (fun x => abs_nonneg (f x))
  have hr := Real.sqrt_nonneg (mean μ (fun x => (f x) ^ 2))
  nlinarith only [h, hroot, hm, hr]

end FiniteMeans

section Blocks

variable {X : Type u} [Fintype X] {M : ℕ}

def blockAverage (f : Fin M → X → ℝ) (x : X) : ℝ :=
  mean (uniformFinWeight M) (fun i => f i x)

omit [Fintype X] in
theorem blockAverage_mem_Icc {f : Fin M → X → ℝ} (hM : 0 < M)
    (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1) (x : X) :
    blockAverage f x ∈ Set.Icc (0 : ℝ) 1 := by
  have hν := isProbabilityWeight_uniformFinWeight hM
  refine ⟨mean_nonneg hν.1 (fun i => (hf i x).1), ?_⟩
  exact (mean_mono hν.1 (fun i => (hf i x).2)).trans_eq (mean_const hν 1)

theorem mean_blockAverage_sq_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hM : 0 < M)
    (f : Fin M → X → ℝ) (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    {a : ℝ} (ha : 0 ≤ a)
    (hpair : ∀ i j, i ≠ j → mean μ (fun x => f i x * f j x) ≤ a) :
    mean μ (fun x => (blockAverage f x) ^ 2) ≤ a + 1 / (M : ℝ) := by
  classical
  have hν := isProbabilityWeight_uniformFinWeight hM
  have hpoint (i j : Fin M) :
      mean μ (fun x => f i x * f j x) ≤ a + if i = j then 1 else 0 := by
    by_cases hij : i = j
    · subst j
      rw [ite_eq_left rfl]
      have hf1 (x : X) : f i x * f i x ≤ 1 :=
        (mul_le_mul_of_nonneg_right (hf i x).2 (hf i x).1).trans
          (by simpa only [one_mul] using (hf i x).2)
      have h := (mean_mono hμ.1 hf1).trans_eq (mean_const hμ 1)
      linarith only [h, ha]
    · rw [ite_eq_right hij, add_zero]
      exact hpair i j hij
  have hdiag (i : Fin M) :
      mean (uniformFinWeight M) (fun j => if i = j then (1 : ℝ) else 0) =
        1 / (M : ℝ) := by
    simp [mean, uniformFinWeight]
  calc
    _ = mean (uniformFinWeight M) (fun i => mean (uniformFinWeight M)
        (fun j => mean μ (fun x => f i x * f j x))) := by
      simpa only [blockAverage, pow_two] using
        mean_product_means μ (uniformFinWeight M) (uniformFinWeight M) f f
    _ ≤ mean (uniformFinWeight M) (fun i => mean (uniformFinWeight M)
        (fun j => a + if i = j then 1 else 0)) :=
      mean_mono hν.1 (fun i => mean_mono hν.1 (hpoint i))
    _ = _ := by
      simp_rw [mean_add, mean_const hν, hdiag]
      rw [mean_const hν]

/-- The `2/M + 4η` block comparison, with no independence assumption on
the observations inside a block. -/
theorem mean_sq_blockAverage_sub_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hM : 0 < M)
    (f g : Fin M → X → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    {a η : ℝ} (haη : 0 ≤ a + η)
    (hff : ∀ i j, i ≠ j → mean μ (fun x => f i x * f j x) ≤ a + η)
    (hgg : ∀ i j, i ≠ j → mean μ (fun x => g i x * g j x) ≤ a + η)
    (hfg : ∀ i j, a - η ≤ mean μ (fun x => f i x * g j x)) :
    mean μ (fun x => (blockAverage f x - blockAverage g x) ^ 2) ≤
      2 / (M : ℝ) + 4 * η := by
  have hν := isProbabilityWeight_uniformFinWeight hM
  have hf2 := mean_blockAverage_sq_le hμ hM f hf haη hff
  have hg2 := mean_blockAverage_sq_le hμ hM g hg haη hgg
  have hfg2 : a - η ≤ mean μ (fun x => blockAverage f x * blockAverage g x) := by
    rw [show (fun x => blockAverage f x * blockAverage g x) =
      (fun x => mean (uniformFinWeight M) (fun i => f i x) *
        mean (uniformFinWeight M) (fun j => g j x)) from rfl,
      mean_product_means]
    calc
      _ = mean (uniformFinWeight M) (fun _ : Fin M =>
        mean (uniformFinWeight M) (fun _ : Fin M => a - η)) := by
          simp_rw [mean_const hν]
      _ ≤ _ := mean_mono hν.1 (fun i => mean_mono hν.1 (hfg i))
  have he : (fun x => (blockAverage f x - blockAverage g x) ^ 2) =
      (fun x => (blockAverage f x) ^ 2 + (blockAverage g x) ^ 2 -
        2 * (blockAverage f x * blockAverage g x)) := by
    funext x
    ring
  rw [he, mean_sub, mean_add, mean_const_mul]
  rw [show 2 / (M : ℝ) = 2 * (1 / (M : ℝ)) by ring]
  linarith only [hf2, hg2, hfg2]

theorem mean_abs_blockAverage_sub_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hM : 0 < M)
    (f g : Fin M → X → ℝ)
    (hf : ∀ i x, f i x ∈ Set.Icc (0 : ℝ) 1)
    (hg : ∀ i x, g i x ∈ Set.Icc (0 : ℝ) 1)
    {a η : ℝ} (haη : 0 ≤ a + η)
    (hff : ∀ i j, i ≠ j → mean μ (fun x => f i x * f j x) ≤ a + η)
    (hgg : ∀ i j, i ≠ j → mean μ (fun x => g i x * g j x) ≤ a + η)
    (hfg : ∀ i j, a - η ≤ mean μ (fun x => f i x * g j x)) :
    mean μ (fun x => |blockAverage f x - blockAverage g x|) ≤
      Real.sqrt (2 / (M : ℝ) + 4 * η) :=
  (mean_abs_le_sqrt_mean_sq hμ _).trans
    (Real.sqrt_le_sqrt (mean_sq_blockAverage_sub_le hμ hM f g hf hg haη hff hgg hfg))

end Blocks

end SingletonTransfer.WeightedKernel
