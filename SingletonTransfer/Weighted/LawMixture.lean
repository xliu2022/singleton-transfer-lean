module

public import SingletonTransfer.Weighted.LawDistance
public import SingletonTransfer.Weighted.FiniteRounding

/-!
# Mixtures of actual finite probability laws

Finite averaging commutes with testing, contracts law distance, and
commutes with independent products when the mixing coordinates are
independent. These identities keep the reservoir experiments explicit.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w

variable {X : Type u} {A : Type v} [Fintype X] [Fintype A]

def mixtureLaw (μ : X → ℝ) (ν : X → A → ℝ) (a : A) : ℝ :=
  mean μ (fun x => ν x a)

theorem isProbabilityWeight_mixtureLaw {μ : X → ℝ} {ν : X → A → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : ∀ x, Palette.IsProbabilityWeight (ν x)) :
    Palette.IsProbabilityWeight (mixtureLaw μ ν) := by
  refine ⟨fun a => mean_nonneg hμ.1 (fun x => (hν x).1 a), ?_⟩
  simp only [mixtureLaw, ← mean_sum, (hν _).2]
  exact mean_const hμ 1

theorem mean_mixtureLaw (μ : X → ℝ) (ν : X → A → ℝ) (f : A → ℝ) :
    mean (mixtureLaw μ ν) f = mean μ (fun x => mean (ν x) f) := by
  simp only [mean, mixtureLaw, mean, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

theorem abs_mean_le_mean_abs {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (f : X → ℝ) :
    |mean μ f| ≤ mean μ (fun x => |f x|) := by
  apply (Finset.abs_sum_le_sum_abs _ _).trans_eq
  apply Finset.sum_congr rfl
  intro x _
  rw [abs_mul, abs_of_nonneg (hμ x)]

theorem lawDistance_mixtureLaw_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (ν ξ : X → A → ℝ) :
    lawDistance (mixtureLaw μ ν) (mixtureLaw μ ξ) ≤
      mean μ (fun x => lawDistance (ν x) (ξ x)) := by
  simp only [lawDistance, mean_sum, mixtureLaw, ← mean_sub]
  exact Finset.sum_le_sum fun a _ => abs_mean_le_mean_abs hμ (fun x => ν x a - ξ x a)

theorem lawDistance_mixtureLaw_const_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (ν : X → A → ℝ) (p : A → ℝ) :
    lawDistance (mixtureLaw μ ν) p ≤ mean μ (fun x => lawDistance (ν x) p) := by
  have he : mixtureLaw μ (fun _ : X => p) = p := by
    funext a
    exact mean_const hμ (p a)
  simpa only [he] using lawDistance_mixtureLaw_le hμ.1 ν (fun _ => p)

variable {J : Type w} {Y : J → Type u} {B : J → Type v}
  [Fintype J] [DecidableEq J] [∀ j, Fintype (Y j)] [∀ j, Fintype (B j)]

omit [∀ j, Fintype (B j)] in
theorem mixtureLaw_pi (μ : ∀ j, Y j → ℝ) (ν : ∀ j, Y j → B j → ℝ) :
    mixtureLaw (piWeight μ) (fun x => piWeight (fun j => ν j (x j))) =
      piWeight (fun j => mixtureLaw (μ j) (ν j)) := by
  funext b
  exact mean_pi_product μ (fun j y => ν j y (b j))

theorem lawDistance_mixture_pi_le {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ)
    {ν ξ : X → ∀ j, B j → ℝ}
    (hν : ∀ x j, Palette.IsProbabilityWeight (ν x j))
    (hξ : ∀ x j, Palette.IsProbabilityWeight (ξ x j)) :
    lawDistance (mixtureLaw μ (fun x => piWeight (ν x)))
      (mixtureLaw μ (fun x => piWeight (ξ x))) ≤
        ∑ j, mean μ (fun x => lawDistance (ν x j) (ξ x j)) := by
  apply (lawDistance_mixtureLaw_le hμ.1 _ _).trans
  rw [← mean_sum]
  exact mean_mono hμ.1 (fun x => lawDistance_pi_le (hν x) (hξ x))

end SingletonTransfer.WeightedKernel
