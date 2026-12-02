module

public import SingletonTransfer.Cherry.K5Holes
public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.BoxMean

/-! Actual finite triple masses and exceptional-cherry bounds for holes. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

theorem tripleMass_expansion (A : PairSystem I X) (μ : X → ℝ) (i j k : I)
    (U V W : Finset X) :
    A.tripleMass μ i j k U V W = mean μ (fun a => mean μ (fun b => mean μ
      (fun c => if a ∈ U ∧ b ∈ V ∧ c ∈ W ∧ A.Edge i j k a b c then 1 else 0))) := by
  simp only [tripleMass, event, mean_prod]
  apply congrArg (mean μ)
  funext a
  apply congrArg (mean μ)
  funext b
  apply congrArg (mean μ)
  funext c
  split_ifs <;> rfl

theorem tripleMass_nonneg (A : PairSystem I X) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (i j k : I) (U V W : Finset X) : 0 ≤ A.tripleMass μ i j k U V W := by
  apply event_nonneg
  intro x
  exact mul_nonneg (hμ x.1) (mul_nonneg (hμ x.2.1) (hμ x.2.2))

theorem tripleMass_mono (A : PairSystem I X) {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (i j k : I) {U V W U' V' W' : Finset X}
    (hU : U ⊆ U') (hV : V ⊆ V') (hW : W ⊆ W') :
    A.tripleMass μ i j k U V W ≤ A.tripleMass μ i j k U' V' W' := by
  apply event_mono
  · intro x
    exact mul_nonneg (hμ x.1) (mul_nonneg (hμ x.2.1) (hμ x.2.2))
  · intro x hx
    exact ⟨hU hx.1, hV hx.2.1, hW hx.2.2.1, hx.2.2.2⟩

theorem tripleMass_swap (A : PairSystem I X) (μ : X → ℝ) (i j k : I)
    (U V W : Finset X) :
    A.tripleMass μ i j k U V W = A.tripleMass μ j i k U W V := by
  rw [tripleMass_expansion, tripleMass_expansion]
  apply congrArg (mean μ)
  funext a
  rw [mean_swap μ μ]
  apply congrArg (mean μ)
  funext c
  apply congrArg (mean μ)
  funext b
  have he : (a ∈ U ∧ b ∈ V ∧ c ∈ W ∧ A.Edge i j k a b c) ↔
      (a ∈ U ∧ c ∈ W ∧ b ∈ V ∧ A.Edge j i k a c b) := by
    rw [A.swap i j k a b c]
    tauto
  exact if_congr he rfl rfl

theorem tripleMass_cycle (A : PairSystem I X) (μ : X → ℝ) (i j k : I)
    (U V W : Finset X) :
    A.tripleMass μ i j k U V W = A.tripleMass μ j k i W U V := by
  rw [tripleMass_expansion, tripleMass_expansion]
  calc
    _ = mean μ (fun a => mean μ (fun c => mean μ
        (fun b => if a ∈ U ∧ b ∈ V ∧ c ∈ W ∧ A.Edge i j k a b c then 1 else 0))) := by
      apply congrArg (mean μ)
      funext a
      exact mean_swap μ μ _
    _ = mean μ (fun c => mean μ (fun a => mean μ
        (fun b => if a ∈ U ∧ b ∈ V ∧ c ∈ W ∧ A.Edge i j k a b c then 1 else 0))) :=
      mean_swap μ μ _
    _ = _ := by
      apply congrArg (mean μ)
      funext c
      apply congrArg (mean μ)
      funext a
      apply congrArg (mean μ)
      funext b
      have he : (a ∈ U ∧ b ∈ V ∧ c ∈ W ∧ A.Edge i j k a b c) ↔
          (c ∈ W ∧ a ∈ U ∧ b ∈ V ∧ A.Edge j k i c a b) := by
        rw [A.cycle i j k a b c]
        tauto
      exact if_congr he rfl rfl

theorem exceptional_event_bound (A : PairSystem I X) {μ : X → ℝ}
    (hμ : IsProbabilityWeight μ) (Φ : PairSet I X) (ε : ℝ) (i j k : I) :
    ε * event (prodWeight μ μ) (fun x => A.Exceptional μ Φ ε i j k x.1 x.2) ≤
      A.tripleMass μ i j k (Φ i j) (Φ i k) (Φ j k) := by
  rw [tripleMass_expansion, event, mean_prod, ← mean_const_mul]
  apply mean_mono hμ.1
  intro a
  rw [← mean_const_mul]
  apply mean_mono hμ.1
  intro b
  by_cases hex : A.Exceptional μ Φ ε i j k a b
  · rw [ite_eq_left hex, mul_one]
    have hbound := hex.2.2
    convert hbound using 1
    apply congrArg (mean μ)
    funext c
    have ha := hex.1
    have hb := hex.2.1
    split_ifs <;> simp_all
  · rw [ite_eq_right hex, mul_zero]
    apply mean_nonneg hμ.1
    intro c
    split_ifs <;> norm_num

theorem Hole.exceptional_event_le {A : PairSystem I X} {μ : X → ℝ}
    (hμ : IsProbabilityWeight μ) {K : Finset I} {Φ : PairSet I X} {error width : ℝ}
    (h : A.Hole μ K Φ error width) {ε : ℝ} (hε : 0 < ε)
    {i j k : I} (hi : i ∈ K) (hj : j ∈ K) (hk : k ∈ K)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    event (prodWeight μ μ) (fun x => A.Exceptional μ Φ ε i j k x.1 x.2) ≤ error/ε := by
  apply (le_div_iff₀ hε).mpr
  have hbound := (A.exceptional_event_bound hμ Φ ε i j k).trans
    (h.2 i hi j hj k hk hij hik hjk)
  simpa only [mul_comm] using hbound

end SingletonTransfer.Cherry.PairSystem
