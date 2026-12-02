module

public import SingletonTransfer.Weighted.InjectionJointMoments

/-! # Actual anchor-membership events have the required positive mass -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.InjectionChannel

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] {s : ℕ}

def anchorEvent (A : Fin s → Finset (∀ i, X i)) : Finset (∀ i, Fin s ↪ X i) := by
  classical
  exact Finset.univ.filter fun a => ∀ j, point a j ∈ A j

@[simp] theorem mem_anchorEvent (A : Fin s → Finset (∀ i, X i)) (a : ∀ i, Fin s ↪ X i) :
    a ∈ anchorEvent A ↔ ∀ j, point a j ∈ A j := by
  classical
  simp [anchorEvent]

theorem jointValue_indicator_eq (A : Fin s → Finset (∀ i, X i)) :
    jointValue (fun j => indicator (A j)) = indicator (anchorEvent A) := by
  classical
  funext a
  by_cases ha : ∀ j, point a j ∈ A j
  · have hentry (j : Fin s) : indicator (A j) (point a j) = 1 := by simp [indicator, ha j]
    have hmem := (mem_anchorEvent A a).2 ha
    have hval : jointValue (fun j => indicator (A j)) a = 1 :=
      Finset.prod_eq_one (fun j _ => hentry j)
    rw [hval]
    simp [indicator, hmem]
  · obtain ⟨j, hj⟩ := not_forall.mp ha
    have hzero : jointValue (fun j => indicator (A j)) a = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (by simp [indicator, hj])
    have hmem : a ∉ anchorEvent A := fun h => hj ((mem_anchorEvent A a).1 h j)
    simp [hzero, indicator, hmem]

theorem anchorEvent_mass_lower {ε : ℝ} (hε : 0 ≤ ε)
    (horder : ∀ i, s ≤ Fintype.card (X i))
    (herr : ∀ j < s, ∀ i, error (Fin j) (X i) ≤ ε)
    (A : Fin s → Finset (∀ i, X i)) :
    (∏ j, mass (piWeight (fun i => uniformWeight (X i))) (A j)) - (s : ℝ) * ε ≤
      mass (piWeight (fun i => uniformWeight (Fin s ↪ X i))) (anchorEvent A) := by
  classical
  have h0 (j : Fin s) (x : ∀ i, X i) : 0 ≤ indicator (A j) x := by
    by_cases hx : x ∈ A j <;> simp [indicator, hx]
  have h1 (j : Fin s) (x : ∀ i, X i) : indicator (A j) x ≤ 1 := by
    by_cases hx : x ∈ A j <;> simp [indicator, hx]
  have h := jointMean_product_abs_le hε horder herr (fun j => indicator (A j)) h0 h1
  simp only [jointMean, jointValue_indicator_eq, mean_indicator] at h
  linarith [(abs_le.mp h).1]

end SingletonTransfer.InjectionChannel
