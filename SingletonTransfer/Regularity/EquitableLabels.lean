module

public import SingletonTransfer.Regularity.LabelRebalance
public import Mathlib.Data.Fintype.Fin
public import Mathlib.Data.Nat.Cast.Order.Field

/-!
# Equitable finite labels

The first `N % q` colours have `N / q + 1` points and the remaining colours
have `N / q` points. Empty colours are allowed when `N < q`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

attribute [local instance] Classical.propDecidable

/-- Explicit quotient-and-remainder target sizes for an equitable partition. -/
def equitableTarget (N q : ℕ) (i : Fin q) : ℕ :=
  N / q + if i.val < N % q then 1 else 0

theorem equitableTarget_bounds (N q : ℕ) (i : Fin q) :
    N / q ≤ equitableTarget N q i ∧ equitableTarget N q i ≤ N / q + 1 := by
  unfold equitableTarget
  split_ifs <;> omega

theorem equitableTarget_eq_div_or_add_one (N q : ℕ) (i : Fin q) :
    equitableTarget N q i = N / q ∨ equitableTarget N q i = N / q + 1 := by
  unfold equitableTarget
  split_ifs <;> simp

theorem equitableTarget_eq_div_of_dvd {N q : ℕ} (h : q ∣ N) (i : Fin q) :
    equitableTarget N q i = N / q := by
  simp [equitableTarget, Nat.mod_eq_zero_of_dvd h]

/-- The explicit targets have the correct total, including `N = 0`. -/
theorem sum_equitableTarget (N : ℕ) {q : ℕ} (hq : 0 < q) :
    ∑ i : Fin q, equitableTarget N q i = N := by
  have hcount : (∑ i : Fin q, if i.val < N % q then 1 else 0) = N % q := by
    calc
      _ = ((Finset.univ : Finset (Fin q)).filter fun i => i.val < N % q).card := by
        rw [← Finset.sum_filter]
        simp
      _ = N % q := by
        rw [Fin.card_filter_val_lt, min_eq_right (Nat.le_of_lt (Nat.mod_lt N hq))]
  simp only [equitableTarget, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hcount]
  simpa only [Nat.cast_id, Nat.add_comm] using Nat.mod_add_div N q

/-- Every target differs from the real average by at most one. -/
theorem equitableTarget_abs_sub_le_one (N : ℕ) {q : ℕ} (hq : 0 < q) (i : Fin q) :
    |(equitableTarget N q i : ℝ) - (N : ℝ) / q| ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hlow : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / q := Nat.cast_div_le
  have hmod : ((N % q : ℕ) : ℝ) < q := by exact_mod_cast Nat.mod_lt N hq
  have heq : ((N % q : ℕ) : ℝ) + (q : ℝ) * (N / q : ℕ) = N := by
    exact_mod_cast Nat.mod_add_div N q
  have hupp : (N : ℝ) / q < ((N / q : ℕ) : ℝ) + 1 := by
    apply (div_lt_iff₀ hqR).mpr
    nlinarith
  obtain ⟨ha, hb⟩ := equitableTarget_bounds N q i
  have haR : ((N / q : ℕ) : ℝ) ≤ equitableTarget N q i := by exact_mod_cast ha
  have hbR : (equitableTarget N q i : ℝ) ≤ (N / q : ℕ) + 1 := by exact_mod_cast hb
  rw [abs_le]
  constructor <;> linarith

/-- When at least one point per colour is available, every target is positive. -/
theorem equitableTarget_pos {N q : ℕ} (hq : 0 < q) (hN : q ≤ N) (i : Fin q) :
    0 < equitableTarget N q i := by
  exact lt_of_lt_of_le (Nat.div_pos hN hq) (equitableTarget_bounds N q i).1

/-- Actual finite labellings attain the quotient-and-remainder targets. -/
theorem exists_equitable_label {X : Type*} [Fintype X] {q : ℕ} (hq : 0 < q) :
    ∃ f : X → Fin q, ∀ i,
      (labelCell f i).card = equitableTarget (Fintype.card X) q i :=
  exists_label_card _ (sum_equitableTarget _ hq)

/-- Any labelling can be made equitable by moving only its total excess. -/
theorem exists_equitable_rebalance {X : Type*} [Fintype X] {q : ℕ}
    (hq : 0 < q) (f : X → Fin q) :
    ∃ g : X → Fin q,
      (∀ i, (labelCell g i).card = equitableTarget (Fintype.card X) q i) ∧
      (Finset.univ.filter fun x => g x ≠ f x).card ≤
        ∑ i, ((labelCell f i).card - equitableTarget (Fintype.card X) q i) := by
  classical
  simpa using exists_label_rebalance f _ (sum_equitableTarget _ hq)

/-- Near-average old fibre sizes have at most `q * (δ + 1)` total excess. -/
theorem equitable_excess_le {X : Type*} [Fintype X] {q : ℕ}
    (hq : 0 < q) (f : X → Fin q) {δ : ℝ}
    (hdev : ∀ i, |((labelCell f i).card : ℝ) - (Fintype.card X : ℝ) / q| ≤ δ) :
    ((∑ i, ((labelCell f i).card - equitableTarget (Fintype.card X) q i) : ℕ) : ℝ) ≤
      (q : ℝ) * (δ + 1) := by
  have hδ : 0 ≤ δ := (abs_nonneg _).trans (hdev ⟨0, hq⟩)
  have heach (i : Fin q) :
      (((labelCell f i).card - equitableTarget (Fintype.card X) q i : ℕ) : ℝ) ≤
        δ + 1 := by
    by_cases hle : equitableTarget (Fintype.card X) q i ≤ (labelCell f i).card
    · rw [Nat.cast_sub hle]
      have ha := (abs_le.mp (hdev i)).2
      have hb := (abs_le.mp (equitableTarget_abs_sub_le_one (Fintype.card X) hq i)).1
      linarith
    · rw [Nat.sub_eq_zero_of_le (Nat.le_of_lt (Nat.lt_of_not_ge hle)), Nat.cast_zero]
      linarith
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ _i : Fin q, (δ + 1) := Finset.sum_le_sum fun i _ => heach i
    _ = (q : ℝ) * (δ + 1) := by simp; ring

/-- Rebalance near-average finite fibres to exact equitable sizes with a real edit bound. -/
theorem exists_equitable_rebalance_of_deviation {X : Type*} [Fintype X] {q : ℕ}
    (hq : 0 < q) (f : X → Fin q) {δ : ℝ}
    (hdev : ∀ i, |((labelCell f i).card : ℝ) - (Fintype.card X : ℝ) / q| ≤ δ) :
    ∃ g : X → Fin q,
      (∀ i, (labelCell g i).card = equitableTarget (Fintype.card X) q i) ∧
      ((Finset.univ.filter fun x => g x ≠ f x).card : ℝ) ≤ (q : ℝ) * (δ + 1) := by
  obtain ⟨g, hg, hchange⟩ := exists_equitable_rebalance hq f
  refine ⟨g, hg, ?_⟩
  have hchangeR : ((Finset.univ.filter fun x => g x ≠ f x).card : ℝ) ≤
      ((∑ i, ((labelCell f i).card - equitableTarget (Fintype.card X) q i) : ℕ) : ℝ) := by
    exact_mod_cast hchange
  exact hchangeR.trans (equitable_excess_le hq f hdev)

end SingletonTransfer.Regularity
