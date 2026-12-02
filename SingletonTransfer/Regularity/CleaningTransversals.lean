module

public import SingletonTransfer.Regularity.Cleaning
public import SingletonTransfer.Weighted.PiKernel

/-!
# A single transversal with simultaneous constituent bounds

An expected total bad mass first gives one actual outcome of positive
probability. Exact subset averaging then selects the retained indices. For
product weights, that outcome is an actual choice of one vertex per cluster.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Cleaning

open scoped BigOperators
open WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {k m : ℕ}

/-- Select an actual positive-weight outcome and a set of indices on which
every exceptional weight is small. The expectation concerns the total mass. -/
theorem exists_outcome_subset_all_weights_lt {X : Type v} [Fintype X]
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (w : X → Face k I → ℝ) (hw : ∀ x e, 0 ≤ w x e)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) {τ : ℝ}
    (hbudget : (m.choose k : ℝ) * mean μ (fun x => ∑ e, w x e) <
      τ * ((Fintype.card I).choose k : ℝ)) :
    ∃ x, 0 < μ x ∧ ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S → w x e < τ := by
  have hmean : mean μ (fun x => (m.choose k : ℝ) * ∑ e, w x e) <
      τ * ((Fintype.card I).choose k : ℝ) := by
    rwa [mean_const_mul]
  obtain ⟨x, hx, htotal⟩ := exists_pos_weight_of_mean_lt hμ hmean
  obtain ⟨S, hS, hclean⟩ := exists_subset_all_weights_lt (w x) (hw x) hkm hmn htotal
  exact ⟨x, hx, S, hS, hclean⟩

/-- The normalized expected-total form has no dependence on the original
number of indices in its error budget. -/
theorem exists_outcome_subset_of_expected_average {X : Type v} [Fintype X]
    {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (w : X → Face k I → ℝ) (hw : ∀ x e, 0 ≤ w x e)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) {ε τ : ℝ}
    (havg : mean μ (fun x => ∑ e, w x e) ≤
      ε * ((Fintype.card I).choose k : ℝ))
    (hbudget : (m.choose k : ℝ) * ε < τ) :
    ∃ x, 0 < μ x ∧ ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S → w x e < τ := by
  apply exists_outcome_subset_all_weights_lt hμ w hw hkm hmn
  have hn : (0 : ℝ) < (Fintype.card I).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hmn))
  calc
    _ ≤ (m.choose k : ℝ) * (ε * ((Fintype.card I).choose k : ℝ)) :=
      mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
    _ = ((m.choose k : ℝ) * ε) * ((Fintype.card I).choose k : ℝ) := by ring
    _ < τ * ((Fintype.card I).choose k : ℝ) := mul_lt_mul_of_pos_right hbudget hn

/-- Individual expected-mass bounds imply the expected-total hypothesis. -/
theorem mean_total_face_weight_le {X : Type v} [Fintype X]
    (μ : X → ℝ) (w : X → Face k I → ℝ) {ε : ℝ}
    (havg : ∀ e, mean μ (fun x => w x e) ≤ ε) :
    mean μ (fun x => ∑ e, w x e) ≤ ε * ((Fintype.card I).choose k : ℝ) := by
  rw [mean_sum]
  calc
    _ ≤ ∑ _e : Face k I, ε := Finset.sum_le_sum fun e _ => havg e
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Face.card,
      nsmul_eq_mul, mul_comm]

variable {V : I → Type v} [∀ i, Fintype (V i)]

/-- For independent cluster choices the selected outcome is a single actual
transversal, and all retained constituents are controlled simultaneously. -/
theorem exists_transversal_subset_of_expected_average
    {μ : ∀ i, V i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (w : (∀ i, V i) → Face k I → ℝ) (hw : ∀ x e, 0 ≤ w x e)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) {ε τ : ℝ}
    (havg : mean (piWeight μ) (fun x => ∑ e, w x e) ≤
      ε * ((Fintype.card I).choose k : ℝ))
    (hbudget : (m.choose k : ℝ) * ε < τ) :
    ∃ x : ∀ i, V i, 0 < piWeight μ x ∧ ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S → w x e < τ :=
  exists_outcome_subset_of_expected_average (isProbabilityWeight_pi hμ)
    w hw hkm hmn havg hbudget

/-- A useful sufficient condition: every constituent has expected exceptional
weight at most `ε`, and `choose(m,k)*ε < τ`. -/
theorem exists_transversal_subset_of_expected_face_bound
    {μ : ∀ i, V i → ℝ} (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (w : (∀ i, V i) → Face k I → ℝ) (hw : ∀ x e, 0 ≤ w x e)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) {ε τ : ℝ}
    (havg : ∀ e, mean (piWeight μ) (fun x => w x e) ≤ ε)
    (hbudget : (m.choose k : ℝ) * ε < τ) :
    ∃ x : ∀ i, V i, 0 < piWeight μ x ∧ ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S → w x e < τ :=
  exists_transversal_subset_of_expected_average hμ w hw hkm hmn
    (mean_total_face_weight_le _ w havg) hbudget

end SingletonTransfer.Regularity.Cleaning
