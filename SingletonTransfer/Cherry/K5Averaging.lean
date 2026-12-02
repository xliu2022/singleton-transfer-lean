module

public import SingletonTransfer.Weighted.NonStrictMeanSelection
public import SingletonTransfer.Weighted.NormalizedRestriction
public import SingletonTransfer.Weighted.BoxMean
public import SingletonTransfer.Weighted.SetSections

/-! Finite probability identities used in the bicoloured five-clique argument. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def event (μ : X → ℝ) (P : X → Prop) : ℝ :=
  mean μ (fun x => if P x then 1 else 0)

theorem event_eq_mass (μ : X → ℝ) (P : X → Prop) :
    event μ P = mass μ (univ.filter P) := by
  simp only [event, mean, mass, sum_filter, mul_ite, mul_one, mul_zero]

theorem event_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x) (P : X → Prop) :
    0 ≤ event μ P := by
  rw [event_eq_mass]
  exact mass_nonneg hμ _

theorem event_le_one {μ : X → ℝ} (hμ : IsProbabilityWeight μ) (P : X → Prop) :
    event μ P ≤ 1 := by
  rw [event_eq_mass]
  exact mass_le_one hμ _

theorem event_mono {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {P Q : X → Prop} (h : ∀ x, P x → Q x) : event μ P ≤ event μ Q := by
  rw [event_eq_mass, event_eq_mass]
  apply mass_mono hμ
  intro x hx
  exact mem_filter.mpr ⟨mem_univ x, h x (mem_filter.mp hx).2⟩

theorem event_congr (μ : X → ℝ) {P Q : X → Prop} (h : ∀ x, P x ↔ Q x) :
    event μ P = event μ Q := by
  unfold event
  congr 1
  funext x
  rw [h x]

theorem event_and_lower {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    (P Q : X → Prop) : event μ P + event μ Q - 1 ≤ event μ (fun x => P x ∧ Q x) := by
  unfold event
  calc
    _ = mean μ (fun x =>
        ((if P x then (1 : ℝ) else 0) + (if Q x then (1 : ℝ) else 0)) - 1) := by
      rw [mean_sub, mean_add, mean_const hμ]
    _ ≤ _ := by
      apply mean_mono hμ.1
      intro x
      split_ifs <;> simp_all

theorem exists_of_event_pos {μ : X → ℝ} {P : X → Prop} (h : 0 < event μ P) :
    ∃ x, P x := by
  by_contra hn
  have hp (x : X) : ¬ P x := fun hx => hn ⟨x, hx⟩
  simp only [event, hp, ite_false, mean, mul_zero, sum_const_zero] at h
  exact (lt_irrefl (0 : ℝ)) h

theorem exists_of_event_add_gt_one {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    {P Q : X → Prop} (h : 1 < event μ P + event μ Q) : ∃ x, P x ∧ Q x := by
  apply exists_of_event_pos
  exact lt_of_lt_of_le (by linarith) (event_and_lower hμ P Q)

theorem exists_of_three_events_gt_two {μ : X → ℝ} (hμ : IsProbabilityWeight μ)
    {P Q R : X → Prop} (h : 2 < event μ P + event μ Q + event μ R) :
    ∃ x, P x ∧ Q x ∧ R x := by
  have hPQ := event_and_lower hμ P Q
  obtain ⟨x, hx, hR⟩ := exists_of_event_add_gt_one hμ
    (P := fun x => P x ∧ Q x) (Q := R) (by linarith)
  exact ⟨x, hx.1, hx.2, hR⟩

theorem exists_pos_weight_of_le_mean {μ g : X → ℝ} {c : ℝ}
    (hμ : IsProbabilityWeight μ) (hmean : c ≤ mean μ g) :
    ∃ x, 0 < μ x ∧ c ≤ g x := by
  have hn : mean μ (fun x => -g x) ≤ -c := by
    have he : mean μ (fun x => -g x) = -mean μ g := by
      simp only [mean, mul_neg, sum_neg_distrib]
    rw [he]
    exact neg_le_neg hmean
  obtain ⟨x, hx, hg⟩ := exists_pos_weight_of_mean_le hμ hn
  exact ⟨x, hx, by linarith⟩

theorem event_pair (μ : X → ℝ) (ν : Y → ℝ) (R : X → Y → Prop) :
    event (prodWeight μ ν) (fun x => R x.1 x.2) =
      mean μ (fun x => event ν (R x)) := by
  exact mean_prod μ ν (fun x => if R x.1 x.2 then 1 else 0)

theorem event_swap (μ : X → ℝ) (ν : Y → ℝ) (R : X → Y → Prop) :
    mean μ (fun x => event ν (R x)) =
      mean ν (fun y => event μ (fun x => R x y)) :=
  mean_swap μ ν (fun x y => if R x y then 1 else 0)

theorem exists_column_event_ge {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : IsProbabilityWeight μ) (hν : IsProbabilityWeight ν)
    (R : X → Y → Prop) {a : ℝ} (hR : ∀ x, a ≤ event ν (R x)) :
    ∃ y, 0 < ν y ∧ a ≤ event μ (fun x => R x y) := by
  apply exists_pos_weight_of_le_mean hν
  rw [← event_swap]
  have h := mean_mono hμ.1 hR
  simpa only [mean_const hμ] using h

def condition (μ : X → ℝ) (P : X → Prop) : X → ℝ :=
  conditionedOn μ (univ.filter P)

theorem condition_probability {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (P : X → Prop) (hP : 0 < event μ P) : IsProbabilityWeight (condition μ P) := by
  apply isProbabilityWeight_conditionedOn hμ
  simpa only [event_eq_mass] using hP

theorem condition_pos {μ : X → ℝ} {P : X → Prop} {x : X}
    (h : 0 < condition μ P x) : P x := by
  by_contra hn
  simp only [condition, conditionedOn, mem_filter, mem_univ, true_and,
    ite_eq_right hn, lt_irrefl] at h

theorem event_condition (μ : X → ℝ) (P Q : X → Prop) :
    event (condition μ P) Q = event μ (fun x => P x ∧ Q x) / event μ P := by
  rw [event, event]
  rw [mean, mean, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro x _
  dsimp only [condition, conditionedOn]
  rw [← event_eq_mass]
  simp only [mem_filter, mem_univ, true_and]
  split_ifs <;> simp_all [div_eq_mul_inv]

end SingletonTransfer.Cherry.K5Averaging
