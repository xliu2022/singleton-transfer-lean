module

public import SingletonTransfer.Hypergraph.Faces
public import SingletonTransfer.Weighted.AlignedSampling
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Tactic.Linarith

/-!
# Cleaning a weighted family of bad index sets

Exact double counting gives an `m`-set on which every `k`-face has small
weight, provided the total weight is small enough. This converts an average
exceptional-mass bound into a simultaneous bound on all retained constituents.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Cleaning

open scoped BigOperators

universe u

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {k m : ℕ}

/-- The total weight of the `k`-faces contained in an actual index subset. -/
def subsetWeight (w : Face k I → ℝ) (S : Finset I) : ℝ :=
  ∑ e : Face k I, if e.val ⊆ S then w e else 0

/-- Every `k`-face lies in exactly `choose(n-k,m-k)` of the `m`-sets. -/
theorem sum_subsetWeight (w : Face k I → ℝ) (hkm : k ≤ m) :
    ∑ S ∈ (Finset.univ : Finset I).powersetCard m, subsetWeight w S =
      ((Fintype.card I - k).choose (m - k) : ℝ) * ∑ e, w e := by
  classical
  unfold subsetWeight
  rw [Finset.sum_comm]
  have hcell (e : Face k I) :
      (∑ S ∈ (Finset.univ : Finset I).powersetCard m,
        if e.val ⊆ S then w e else 0) =
        ((Fintype.card I - k).choose (m - k) : ℝ) * w e := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      Finset.card_filter_powersetCard_subset e.val Finset.univ m
        (Finset.subset_univ _) (by simpa only [e.property] using hkm),
      Finset.card_univ, e.property]
  simp only [hcell, Finset.mul_sum]

/-- Some `m`-set has at most the mean inherited face weight. The statement
uses exact binomial factors and does not require weights to be nonnegative. -/
theorem exists_subset_weight_le (w : Face k I → ℝ)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) :
    ∃ S : Finset I, S.card = m ∧
      ((Fintype.card I).choose k : ℝ) * subsetWeight w S ≤
        (m.choose k : ℝ) * ∑ e, w e := by
  classical
  by_contra! h
  have hnonempty : ((Finset.univ : Finset I).powersetCard m).Nonempty :=
    Finset.powersetCard_nonempty.mpr (by simpa only [Finset.card_univ] using hmn)
  have hsum := Finset.sum_lt_sum_of_nonempty hnonempty
    (fun S hS => h S (Finset.mem_powersetCard.mp hS).2)
  simp only [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
    nsmul_eq_mul] at hsum
  rw [← Finset.mul_sum, sum_subsetWeight w hkm] at hsum
  have hchoose : ((Fintype.card I).choose m : ℝ) * (m.choose k : ℝ) =
      ((Fintype.card I).choose k : ℝ) *
        ((Fintype.card I - k).choose (m - k) : ℝ) := by
    exact_mod_cast (Nat.choose_mul (n := Fintype.card I) hkm)
  have hscaled := congrArg (fun x : ℝ => x * ∑ e, w e) hchoose
  nlinarith only [hsum, hscaled]

theorem weight_le_subsetWeight {w : Face k I → ℝ} (hw : ∀ e, 0 ≤ w e)
    {S : Finset I} (e : Face k I) (he : e.val ⊆ S) :
    w e ≤ subsetWeight w S := by
  classical
  have h := Finset.single_le_sum
    (fun a (_ : a ∈ (Finset.univ : Finset (Face k I))) =>
      show 0 ≤ if a.val ⊆ S then w a else 0 by split_ifs <;> simp_all)
    (Finset.mem_univ e)
  simpa only [he, ite_true, subsetWeight] using h

/-- A small total exceptional weight yields a genuine `m`-set on which
every retained constituent has weight strictly below the threshold. -/
theorem exists_subset_all_weights_lt (w : Face k I → ℝ) (hw : ∀ e, 0 ≤ w e)
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) {τ : ℝ}
    (hbudget : (m.choose k : ℝ) * (∑ e, w e) <
      τ * ((Fintype.card I).choose k : ℝ)) :
    ∃ S : Finset I, S.card = m ∧ ∀ e : Face k I, e.val ⊆ S → w e < τ := by
  obtain ⟨S, hS, hsum⟩ := exists_subset_weight_le w hkm hmn
  have hn : (0 : ℝ) < (Fintype.card I).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hmn))
  refine ⟨S, hS, ?_⟩
  intro e he
  have hle := mul_le_mul_of_nonneg_left (weight_le_subsetWeight hw e he) hn.le
  have hlt := (hle.trans hsum).trans_lt hbudget
  exact (mul_lt_mul_iff_right₀ hn).mp (by simpa only [mul_comm τ] using hlt)

/-- In normalized form, the threshold only needs to exceed `choose(m,k)`
times the average exceptional weight of a constituent. -/
theorem exists_subset_all_weights_lt_of_average (w : Face k I → ℝ)
    (hw : ∀ e, 0 ≤ w e) (hkm : k ≤ m) (hmn : m ≤ Fintype.card I)
    {ε τ : ℝ} (havg : (∑ e, w e) ≤ ε * ((Fintype.card I).choose k : ℝ))
    (hbudget : (m.choose k : ℝ) * ε < τ) :
    ∃ S : Finset I, S.card = m ∧ ∀ e : Face k I, e.val ⊆ S → w e < τ := by
  have hn : (0 : ℝ) < (Fintype.card I).choose k :=
    Nat.cast_pos.mpr (Nat.choose_pos (hkm.trans hmn))
  apply exists_subset_all_weights_lt w hw hkm hmn
  calc
    _ ≤ (m.choose k : ℝ) * (ε * ((Fintype.card I).choose k : ℝ)) :=
      mul_le_mul_of_nonneg_left havg (Nat.cast_nonneg _)
    _ = ((m.choose k : ℝ) * ε) * ((Fintype.card I).choose k : ℝ) := by ring
    _ < τ * ((Fintype.card I).choose k : ℝ) := mul_lt_mul_of_pos_right hbudget hn

end SingletonTransfer.Regularity.Cleaning
