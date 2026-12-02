module

public import SingletonTransfer.Reduced.SamplingProducts

/-!
# Exact coordinate conditioning under replacement and sampling

The distribution at a prescribed coordinate is irrelevant after it is
fixed. Product pushforwards and empirical replacement preserve the actual
conditional mean, including repeated sample occurrences.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open Reduced.Sampling

universe u v w
variable {ι : Type u} {X : ι → Type v} {Y : ι → Type w}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

omit [∀ i, Fintype (Y i)] in
theorem coordinateMean_weights_congr {μ ν : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (f : (∀ i, X i) → ℝ) (i : ι) (a : X i)
    (hrest : ∀ j, j ≠ i → μ j = ν j) :
    coordinateMean μ f i a = coordinateMean ν f i a := by
  rw [coordinateMean_eq_split hμ, coordinateMean_eq_split hν]
  have he : (fun j : {j : ι // j ≠ i} => μ j) =
      (fun j : {j : ι // j ≠ i} => ν j) := by
    funext j
    exact hrest j j.property
  rw [he]

omit [∀ i, Fintype (Y i)] in
theorem coordinateMean_update_weight {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i : ι) (a : X i) (ν : X i → ℝ)
    (hν : Palette.IsProbabilityWeight ν) :
    coordinateMean (Function.update μ i ν) f i a = coordinateMean μ f i a := by
  have hnew : ∀ j, Palette.IsProbabilityWeight (Function.update μ i ν j) := by
    intro j
    by_cases hji : j = i
    · subst j
      simpa only [Function.update_self] using hν
    · simpa only [Function.update_of_ne hji] using hμ j
  exact coordinateMean_weights_congr hnew hμ f i a
    (fun j hji => Function.update_of_ne hji ν μ)

/-- Coordinate conditioning commutes with arbitrary independent sample maps. -/
theorem coordinateMean_pushWeight_pi (σ : ∀ i, Y i → X i)
    (μ : ∀ i, Y i → ℝ) (f : (∀ i, X i) → ℝ) (i : ι) (a : Y i) :
    coordinateMean (fun j => Palette.pushWeight (σ j) (μ j)) f i (σ i a) =
      coordinateMean μ (fun y => f (fun j => σ j (y j))) i a := by
  rw [coordinateMean, ← pushWeight_pi_map, mean_pushWeight]
  apply congrArg (mean (piWeight μ))
  funext y
  change f (Function.update (fun j => σ j (y j)) i (σ i a)) =
    f (fun j => σ j (Function.update y i a j))
  apply congrArg f
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.update_self]
  · simp only [Function.update_of_ne hji]

omit [∀ i, Fintype (Y i)] in
/-- Replacing another class by a sample list gives a sample average of the
old two-coordinate section function. -/
theorem coordinateMean_update_empirical {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i j : ι) (a : X i)
    {t : ℕ} (σ : Fin t → X j) :
    coordinateMean (Function.update μ j (Palette.pushWeight σ (uniformWeight (Fin t))))
      f i a = average (coordinateMean μ (fun x => f (Function.update x i a)) j ∘ σ) := by
  exact mean_pi_update_empirical hμ (fun x => f (Function.update x i a)) j σ

omit [∀ i, Fintype (Y i)] in
/-- Averaging the same section over an unchanged full uniform class
recovers the old conditional mean. -/
theorem average_coordinateMean_fixed {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (f : (∀ i, X i) → ℝ) (i j : ι) (a : X i)
    (hj : μ j = uniformWeight (X j)) :
    average (coordinateMean μ (fun x => f (Function.update x i a)) j) =
      coordinateMean μ f i a := by
  rw [average_eq_mean, ← hj]
  exact mean_coordinateMean hμ (fun x => f (Function.update x i a)) j

end SingletonTransfer.WeightedKernel
