module

public import SingletonTransfer.Weighted.EmpiricalBlockLaws
public import SingletonTransfer.Weighted.LawMixture

/-!
# Conditional empirical products are actual mixtures of sampled observations

Each block position is sampled independently. Interchanging the finite sums
identifies the resulting joint observation law exactly, even when every
observation depends on the same latent pair variable.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {X : Type u} {A : Type v} {J : Type w}
  [Fintype X] [Fintype A] [Fintype J] [DecidableEq J] {M : ℕ}

omit [Fintype A] [Fintype J] [DecidableEq J] in
theorem pushWeight_apply_eq_mean (μ : X → ℝ) (f : X → A) (a : A) :
    Palette.pushWeight f μ a = mean μ (fun x => if f x = a then (1 : ℝ) else 0) := by
  classical
  simp only [Palette.pushWeight, Finset.sum_filter, mean]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : f x = a <;> simp only [hx, ite_true, ite_false, mul_one, mul_zero]

def blockJointLaw (μ : X → ℝ) (f : J → Fin M → X → A) : (J → A) → ℝ :=
  mixtureLaw μ (fun x => piWeight (fun j => blockLaw (f j) x))

def sampledObservationLaw (μ : X → ℝ) (f : J → Fin M → X → A)
    (u : J → Fin M) : (J → A) → ℝ :=
  Palette.pushWeight (fun x j => f j (u j) x) μ

omit [Fintype A] in
theorem blockJointLaw_eq_mixture (μ : X → ℝ) (f : J → Fin M → X → A) :
    blockJointLaw μ f = mixtureLaw (piWeight (fun _ : J => uniformFinWeight M))
      (sampledObservationLaw μ f) := by
  classical
  funext a
  change mean μ (fun x => ∏ j, blockLaw (f j) x (a j)) =
    mean (piWeight (fun _ : J => uniformFinWeight M))
      (fun u => Palette.pushWeight (fun x j => f j (u j) x) μ a)
  simp_rw [pushWeight_apply_eq_mean]
  rw [mean_swap]
  apply congrArg (mean μ)
  funext x
  calc
    _ = mean (piWeight (fun _ : J => uniformFinWeight M))
        (fun u => ∏ j, observationIndicator (f j (u j)) (a j) x) := by
      rw [mean_pi_product (fun _ : J => uniformFinWeight M)
        (fun j u => observationIndicator (f j u) (a j) x)]
      apply Finset.prod_congr rfl
      intro j _
      exact blockLaw_eq_average (f j) x (a j)
    _ = _ := by
      apply congrArg (mean (piWeight (fun _ : J => uniformFinWeight M)))
      funext u
      by_cases h : (fun j => f j (u j) x) = a
      · rw [ite_eq_left h]
        apply Finset.prod_eq_one
        intro j _
        exact ite_eq_left (congrFun h j)
      · rw [ite_eq_right h]
        have hex : ∃ j, f j (u j) x ≠ a j := by
          simpa only [funext_iff, not_forall] using h
        obtain ⟨j,hj⟩ := hex
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        exact ite_eq_right hj

theorem isProbabilityWeight_blockJointLaw {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hM : 0 < M) (f : J → Fin M → X → A) :
    Palette.IsProbabilityWeight (blockJointLaw μ f) :=
  isProbabilityWeight_mixtureLaw hμ
    (fun x => isProbabilityWeight_pi (fun j => isProbabilityWeight_blockLaw (f j) hM x))

theorem lawDistance_blockJointLaw_le (μ : X → ℝ) (hM : 0 < M)
    (f : J → Fin M → X → A) (p : (J → A) → ℝ) {η : ℝ}
    (hclose : ∀ u, lawDistance (sampledObservationLaw μ f u) p ≤ η) :
    lawDistance (blockJointLaw μ f) p ≤ η := by
  rw [blockJointLaw_eq_mixture]
  have hprob := isProbabilityWeight_pi (fun _ : J => isProbabilityWeight_uniformFinWeight hM)
  exact (lawDistance_mixtureLaw_const_le hprob _ p).trans
    ((mean_mono hprob.1 hclose).trans_eq (mean_const hprob η))

end SingletonTransfer.WeightedKernel
