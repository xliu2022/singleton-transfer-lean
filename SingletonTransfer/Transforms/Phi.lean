module

public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# The ordinary-density transformation

The polynomial `bernstein q k` and its maximization `phi q k` are the
quantities B_{q,k} and Φ_{q,k} from the manuscript.
-/

@[expose] public section

noncomputable section

open Finset Set

namespace SingletonTransfer

/-- The probability that the root coordinates do not repeat when all q
root weights are equal and their total is s. -/
def bernstein (q k : ℕ) (s : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (Nat.choose k j : ℝ) * (Nat.descFactorial q j : ℝ) / (q : ℝ) ^ j *
      s ^ j * (1 - s) ^ (k - j)

/-- The weighted root-extension objective with data density a. -/
def phiObjective (q k : ℕ) (a s : ℝ) : ℝ :=
  bernstein q k s - (1 - a) * (1 - s) ^ k

/-- The scalar transformation defined by maximizing over total root weight. -/
def phi (q k : ℕ) (a : ℝ) : ℝ :=
  sSup (phiObjective q k a '' Set.Icc 0 1)

theorem continuous_bernstein (q k : ℕ) : Continuous (bernstein q k) := by
  unfold bernstein
  apply continuous_finsetSum
  intro j hj
  exact (continuous_const.mul (continuous_id.pow j)).mul
    ((continuous_const.sub continuous_id).pow (k - j))

theorem continuous_phiObjective (q k : ℕ) (a : ℝ) :
    Continuous (phiObjective q k a) :=
  (continuous_bernstein q k).sub
    (continuous_const.mul ((continuous_const.sub continuous_id).pow k))

theorem phi_exists_max (q k : ℕ) (a : ℝ) :
    ∃ s ∈ Set.Icc (0 : ℝ) 1, phi q k a = phiObjective q k a s ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, phiObjective q k a t ≤ phiObjective q k a s := by
  obtain ⟨s, hs, hm⟩ := isCompact_Icc.exists_isMaxOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1))
    (continuous_phiObjective q k a).continuousOn
  have hgreat : IsGreatest (phiObjective q k a '' Set.Icc 0 1)
      (phiObjective q k a s) := by
    refine ⟨⟨s, hs, rfl⟩, ?_⟩
    rintro y ⟨t, ht, rfl⟩
    exact hm ht
  exact ⟨s, hs, hgreat.csSup_eq, fun t ht => hm ht⟩

theorem phiObjective_le_phi (q k : ℕ) (a : ℝ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : phiObjective q k a s ≤ phi q k a := by
  obtain ⟨t, ht, he, hm⟩ := phi_exists_max q k a
  rw [he]
  exact hm s hs

theorem phi_le (q k : ℕ) (a : ℝ) {b : ℝ}
    (hb : ∀ s ∈ Set.Icc (0 : ℝ) 1, phiObjective q k a s ≤ b) :
    phi q k a ≤ b := by
  obtain ⟨s, hs, he, hm⟩ := phi_exists_max q k a
  rw [he]
  exact hb s hs

@[simp] theorem bernstein_zero (q k : ℕ) : bernstein q k 0 = 1 := by
  unfold bernstein
  rw [Finset.sum_eq_single 0]
  · simp
  · intro j hj hj0
    simp [zero_pow hj0]
  · simp

@[simp] theorem phiObjective_zero (q k : ℕ) (a : ℝ) :
    phiObjective q k a 0 = a := by simp [phiObjective]

theorem le_phi (q k : ℕ) (a : ℝ) : a ≤ phi q k a := by
  simpa using phiObjective_le_phi q k a (s := 0) (by constructor <;> norm_num)

theorem phi_nonneg (q k : ℕ) {a : ℝ} (ha : 0 ≤ a) : 0 ≤ phi q k a :=
  ha.trans (le_phi q k a)

theorem phiObjective_mono (q k : ℕ) {a b s : ℝ} (hab : a ≤ b)
    (hs : s ≤ 1) : phiObjective q k a s ≤ phiObjective q k b s := by
  have hp : 0 ≤ (1 - s) ^ k := pow_nonneg (sub_nonneg.mpr hs) k
  unfold phiObjective
  nlinarith

theorem phi_mono (q k : ℕ) : Monotone (phi q k) := by
  intro a b hab
  apply phi_le
  intro s hs
  exact (phiObjective_mono q k hab hs.2).trans (phiObjective_le_phi q k b hs)


private theorem descFactorial_div_pow_le_one (q j : ℕ) (hq : 0 < q) :
    (Nat.descFactorial q j : ℝ) / (q : ℝ) ^ j ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_le_one (pow_pos hqR j)).mpr
  exact_mod_cast Nat.descFactorial_le_pow q j

private theorem descFactorial_div_pow_lt_one (q k : ℕ) (hq : 0 < q) (hk : 2 ≤ k) :
    (Nat.descFactorial q k : ℝ) / (q : ℝ) ^ k < 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  apply (div_lt_one (pow_pos hqR k)).mpr
  exact_mod_cast Nat.descFactorial_lt_pow (Nat.ne_of_gt hq) hk

private theorem bernstein_term_le (q k j : ℕ) (hq : 0 < q)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) :
    (Nat.choose k j : ℝ) * (Nat.descFactorial q j : ℝ) / (q : ℝ) ^ j *
        s ^ j * (1 - s) ^ (k - j) ≤
      (Nat.choose k j : ℝ) * s ^ j * (1 - s) ^ (k - j) := by
  have hc : (Nat.choose k j : ℝ) * (Nat.descFactorial q j : ℝ) / (q : ℝ) ^ j ≤
      (Nat.choose k j : ℝ) := by
    calc
      _ = (Nat.choose k j : ℝ) * ((Nat.descFactorial q j : ℝ) / (q : ℝ) ^ j) := by ring
      _ ≤ (Nat.choose k j : ℝ) * 1 := mul_le_mul_of_nonneg_left
        (descFactorial_div_pow_le_one q j hq) (Nat.cast_nonneg _)
      _ = _ := mul_one _
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_nonneg hs.1 j))
    (pow_nonneg (sub_nonneg.mpr hs.2) (k - j))

private theorem binomial_basis_sum (k : ℕ) (s : ℝ) :
    (∑ j ∈ Finset.range (k + 1),
      (Nat.choose k j : ℝ) * s ^ j * (1 - s) ^ (k - j)) = 1 := by
  calc
    _ = (s + (1 - s)) ^ k := by
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j hj
      ring
    _ = 1 := by simp

theorem bernstein_nonneg (q k : ℕ) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ bernstein q k s := by
  unfold bernstein
  apply Finset.sum_nonneg
  intro j hj
  have hs0 : 0 ≤ s := hs.1
  have hd : 0 ≤ (1 - s) := sub_nonneg.mpr hs.2
  positivity

theorem bernstein_le_one (q k : ℕ) (hq : 0 < q) {s : ℝ}
    (hs : s ∈ Set.Icc (0 : ℝ) 1) : bernstein q k s ≤ 1 := by
  rw [← binomial_basis_sum k s]
  exact Finset.sum_le_sum fun j hj => bernstein_term_le q k j hq hs

theorem bernstein_lt_one (q k : ℕ) (hq : 0 < q) (hk : 2 ≤ k)
    {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hspos : 0 < s) :
    bernstein q k s < 1 := by
  rw [← binomial_basis_sum k s]
  refine Finset.sum_lt_sum (fun j hj => bernstein_term_le q k j hq hs) ?_
  refine ⟨k, Finset.mem_range.mpr (Nat.lt_succ_self k), ?_⟩
  simp only [Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self, pow_zero, mul_one]
  simpa using mul_lt_mul_of_pos_right (descFactorial_div_pow_lt_one q k hq hk)
    (pow_pos hspos k)

theorem phiObjective_le_one (q k : ℕ) (hq : 0 < q) {a s : ℝ}
    (ha : a ≤ 1) (hs : s ∈ Set.Icc (0 : ℝ) 1) : phiObjective q k a s ≤ 1 := by
  unfold phiObjective
  have hn := mul_nonneg (sub_nonneg.mpr ha) (pow_nonneg (sub_nonneg.mpr hs.2) k)
  linarith [bernstein_le_one q k hq hs]

theorem phi_le_one (q k : ℕ) (hq : 0 < q) {a : ℝ} (ha : a ≤ 1) :
    phi q k a ≤ 1 :=
  phi_le q k a fun _s hs => phiObjective_le_one q k hq ha hs

theorem phi_lt_one (q k : ℕ) (hq : 0 < q) (hk : 2 ≤ k)
    {a : ℝ} (ha : a < 1) : phi q k a < 1 := by
  obtain ⟨s, hs, he, hm⟩ := phi_exists_max q k a
  rw [he]
  by_cases hs0 : s = 0
  · simpa [hs0] using ha
  have hB := bernstein_lt_one q k hq hk hs (lt_of_le_of_ne hs.1 (Ne.symm hs0))
  have hn := mul_nonneg (sub_nonneg.mpr ha.le) (pow_nonneg (sub_nonneg.mpr hs.2) k)
  unfold phiObjective
  linarith

theorem phi_mem_Icc (q k : ℕ) (hq : 0 < q) {a : ℝ}
    (ha : a ∈ Set.Icc (0 : ℝ) 1) : phi q k a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨phi_nonneg q k ha.1, phi_le_one q k hq ha.2⟩


theorem phi_le_phi_add_abs (q k : ℕ) (a b : ℝ) :
    phi q k a ≤ phi q k b + |a - b| := by
  apply phi_le
  intro s hs
  have hp0 : 0 ≤ (1 - s) ^ k := pow_nonneg (sub_nonneg.mpr hs.2) k
  have hp1 : (1 - s) ^ k ≤ 1 := pow_le_one₀ (sub_nonneg.mpr hs.2) (by linarith [hs.1])
  have hprod : (a - b) * (1 - s) ^ k ≤ |a - b| := by
    calc
      _ ≤ |a - b| * (1 - s) ^ k := mul_le_mul_of_nonneg_right (le_abs_self _) hp0
      _ ≤ |a - b| * 1 := mul_le_mul_of_nonneg_left hp1 (abs_nonneg _)
      _ = _ := mul_one _
  have hval := phiObjective_le_phi q k b hs
  unfold phiObjective at hval ⊢
  nlinarith

theorem abs_phi_sub_le (q k : ℕ) (a b : ℝ) :
    |phi q k a - phi q k b| ≤ |a - b| := by
  have hab := phi_le_phi_add_abs q k a b
  have hba := phi_le_phi_add_abs q k b a
  rw [abs_sub_comm b a] at hba
  exact abs_le.mpr ⟨by linarith, by linarith⟩

theorem lipschitzWith_phi (q k : ℕ) : LipschitzWith 1 (phi q k) := by
  apply LipschitzWith.of_dist_le_mul
  intro a b
  simpa [Real.dist_eq] using abs_phi_sub_le q k a b

theorem continuous_phi (q k : ℕ) : Continuous (phi q k) :=
  (lipschitzWith_phi q k).continuous

/-- In uniformity three the Bernstein polynomial has a short closed form. -/
theorem bernstein_three (q : ℕ) (hq : 0 < q) (s : ℝ) :
    bernstein q 3 s = 1 - 3 * s ^ 2 / (q : ℝ) + 2 * s ^ 3 / (q : ℝ) ^ 2 := by
  by_cases hq1 : q = 1
  · subst q
    norm_num [bernstein, Finset.sum_range_succ, Nat.descFactorial_succ]
    ring
  have hq2 : 2 ≤ q := by omega
  have hqR : (q : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hq)
  have h2 : (Nat.descFactorial q 2 : ℝ) = (q : ℝ) * ((q : ℝ) - 1) := by
    rw [show 2 = 1 + 1 by rfl, Nat.descFactorial_succ, Nat.cast_mul,
      Nat.descFactorial_one, Nat.cast_sub (by omega : 1 ≤ q)]
    norm_num
    ring
  have h3 : (Nat.descFactorial q 3 : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) * ((q : ℝ) - 2) := by
    rw [show 3 = 2 + 1 by rfl, Nat.descFactorial_succ, Nat.cast_mul, h2,
      Nat.cast_sub hq2]
    norm_num
    ring
  norm_num only [bernstein, Finset.sum_range_succ, Finset.sum_range_zero,
    Nat.choose, Nat.descFactorial_zero, Nat.descFactorial_one,
    Nat.cast_one, Nat.cast_zero, Nat.cast_ofNat, pow_zero, pow_one,
    Nat.sub_self, Nat.sub_zero, Nat.reduceSub, one_mul, mul_one, zero_add,
    Nat.cast_add, Nat.cast_mul]
  rw [h2, h3]
  field_simp
  ring

theorem phiObjective_three (q : ℕ) (hq : 0 < q) (a s : ℝ) :
    phiObjective q 3 a s =
      1 - 3 * s ^ 2 / (q : ℝ) + 2 * s ^ 3 / (q : ℝ) ^ 2 - (1 - a) * (1 - s) ^ 3 := by
  rw [phiObjective, bernstein_three q hq]


@[simp] theorem phi_one (q k : ℕ) (hq : 0 < q) : phi q k 1 = 1 :=
  le_antisymm (phi_le_one q k hq le_rfl) (le_phi q k 1)

end SingletonTransfer
