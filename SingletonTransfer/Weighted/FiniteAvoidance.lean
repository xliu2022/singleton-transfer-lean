module

public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.BoxMean

/-! # Simultaneous avoidance from an actual finite weighted union bound -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {X : Type u} {J : Type v} [Fintype X] [Fintype J]

attribute [local instance] Classical.propDecidable

/-- Bounds may differ between events. Their summed actual probability
being below one supplies one sample avoiding every event. -/
theorem exists_forall_not_of_sum_mean_lt_one {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (bad : J → X → Prop)
    (hsum : (∑ j, mean μ (fun x => if bad j x then (1 : ℝ) else 0)) < 1) :
    ∃ x, ∀ j, ¬ bad j x := by
  by_contra hnone
  have hpoint (x : X) : (1 : ℝ) ≤ ∑ j, if bad j x then (1 : ℝ) else 0 := by
    have hex : ∃ j, bad j x := by
      by_contra h
      apply hnone
      exact ⟨x, fun j hj => h ⟨j, hj⟩⟩
    obtain ⟨j, hj⟩ := hex
    have h := Finset.single_le_sum
      (f := fun j => if bad j x then (1 : ℝ) else 0)
      (fun _ _ => by split <;> norm_num) (Finset.mem_univ j)
    simpa only [hj, ite_true] using h
  have hmean := mean_mono hμ.1 hpoint
  rw [mean_const hμ, mean_sum] at hmean
  exact (not_lt_of_ge hmean) hsum

/-- Two families of events can have different probability bounds. -/
theorem exists_avoid_two_families {L : Type v} [Fintype L] {μ : X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (bad : J → X → Prop) (other : L → X → Prop)
    {a b : ℝ}
    (hbad : ∀ j, mean μ (fun x => if bad j x then (1 : ℝ) else 0) ≤ a)
    (hother : ∀ l, mean μ (fun x => if other l x then (1 : ℝ) else 0) ≤ b)
    (hsum : (Fintype.card J : ℝ) * a + (Fintype.card L : ℝ) * b < 1) :
    ∃ x, (∀ j, ¬ bad j x) ∧ ∀ l, ¬ other l x := by
  let both : J ⊕ L → X → Prop := Sum.elim bad other
  have hbound : (∑ j, mean μ (fun x => if both j x then (1 : ℝ) else 0)) < 1 := by
    rw [Fintype.sum_sum_type]
    change (∑ j, mean μ (fun x => if bad j x then (1 : ℝ) else 0)) +
      (∑ l, mean μ (fun x => if other l x then (1 : ℝ) else 0)) < 1
    have h := add_le_add (Finset.sum_le_sum (s := Finset.univ) (fun j _ => hbad j))
      (Finset.sum_le_sum (s := Finset.univ) (fun l _ => hother l))
    simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h
    exact h.trans_lt hsum
  obtain ⟨x, hx⟩ := exists_forall_not_of_sum_mean_lt_one hμ both hbound
  exact ⟨x, (fun j => hx (Sum.inl j)), (fun l => hx (Sum.inr l))⟩

end SingletonTransfer.WeightedKernel
