module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# The rational density transformation

The map `psi q a` is Ψ_q(a) in *From forbidden families to single
forbidden hypergraphs*.  These results prove the scalar part of
Proposition 7.1 and the algebra used in Theorem 4.25.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

/-- The rational transformation Ψ_q, including the identity case q = 0. -/
def psi (q : ℕ) (a : ℝ) : ℝ :=
  1 - (1 - a) / (1 + (q : ℝ) * (1 - a))

theorem psi_denominator_pos (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    0 < 1 + (q : ℝ) * (1 - a) := by
  have h := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (sub_nonneg.mpr ha)
  linarith

theorem psi_denominator_ge_one (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    1 ≤ 1 + (q : ℝ) * (1 - a) := by
  have h := mul_nonneg (Nat.cast_nonneg q : (0 : ℝ) ≤ q) (sub_nonneg.mpr ha)
  linarith

@[simp] theorem psi_zero (a : ℝ) : psi 0 a = a := by simp [psi]

@[simp] theorem psi_one (q : ℕ) : psi q 1 = 1 := by simp [psi]

theorem one_sub_psi (q : ℕ) (a : ℝ) :
    1 - psi q a = (1 - a) / (1 + (q : ℝ) * (1 - a)) := by
  simp [psi]

theorem psi_le_one (q : ℕ) {a : ℝ} (ha : a ≤ 1) : psi q a ≤ 1 := by
  have h := div_nonneg (sub_nonneg.mpr ha) (le_of_lt (psi_denominator_pos q ha))
  dsimp [psi]
  linarith

theorem psi_lt_one (q : ℕ) {a : ℝ} (ha : a < 1) : psi q a < 1 := by
  have h := div_pos (sub_pos.mpr ha) (psi_denominator_pos q ha.le)
  dsimp [psi]
  linarith

theorem le_psi (q : ℕ) {a : ℝ} (ha : a ≤ 1) : a ≤ psi q a := by
  have h := div_le_self (sub_nonneg.mpr ha) (psi_denominator_ge_one q ha)
  dsimp [psi]
  linarith

theorem psi_nonneg (q : ℕ) {a : ℝ} (ha : 0 ≤ a) (ha' : a ≤ 1) :
    0 ≤ psi q a := ha.trans (le_psi q ha')

theorem psi_mem_Icc (q : ℕ) {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) :
    psi q a ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨psi_nonneg q ha.1 ha.2, psi_le_one q ha.2⟩

theorem psi_sub_psi (q : ℕ) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    psi q b - psi q a =
      (b - a) / ((1 + (q : ℝ) * (1 - a)) * (1 + (q : ℝ) * (1 - b))) := by
  have hda := ne_of_gt (psi_denominator_pos q ha)
  have hdb := ne_of_gt (psi_denominator_pos q hb)
  calc
    psi q b - psi q a =
        (1 - a) / (1 + (q : ℝ) * (1 - a)) -
          (1 - b) / (1 + (q : ℝ) * (1 - b)) := by dsimp [psi]; ring
    _ = ((1 - a) * (1 + (q : ℝ) * (1 - b)) -
          (1 + (q : ℝ) * (1 - a)) * (1 - b)) /
          ((1 + (q : ℝ) * (1 - a)) * (1 + (q : ℝ) * (1 - b))) :=
        div_sub_div _ _ hda hdb
    _ = _ := by congr 1; ring

theorem psi_strictMonoOn (q : ℕ) : StrictMonoOn (psi q) (Set.Iic (1 : ℝ)) := by
  intro a ha b hb hab
  have hd := mul_pos (psi_denominator_pos q ha) (psi_denominator_pos q hb)
  have h := div_pos (sub_pos.mpr hab) hd
  rw [← psi_sub_psi q ha hb] at h
  linarith

theorem psi_mono (q : ℕ) {a b : ℝ} (hab : a ≤ b) (hb : b ≤ 1) :
    psi q a ≤ psi q b :=
  (psi_strictMonoOn q).monotoneOn (hab.trans hb) hb hab

theorem psi_lt_psi_iff (q : ℕ) {a b : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) :
    psi q a < psi q b ↔ a < b := by
  constructor
  · intro h
    by_contra hn
    exact (not_le_of_gt h) (psi_mono q (le_of_not_gt hn) ha)
  · exact psi_strictMonoOn q ha hb

theorem psi_comp (p q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    psi p (psi q a) = psi (p + q) a := by
  have hq := ne_of_gt (psi_denominator_pos q ha)
  change 1 - (1 - psi q a) / (1 + (p : ℝ) * (1 - psi q a)) = _
  rw [one_sub_psi]
  rw [← mul_div_assoc, one_add_div hq, div_div_div_cancel_right₀ hq]
  dsimp [psi]
  congr 2
  push_cast
  ring

theorem psi_succ (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    psi (q + 1) a = psi 1 (psi q a) := by
  rw [psi_comp 1 q ha, Nat.add_comm 1 q]

theorem psi_mono_parameter {p q : ℕ} (hpq : p ≤ q) {a : ℝ} (ha : a ≤ 1) :
    psi p a ≤ psi q a := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le hpq
  rw [Nat.add_comm p r, ← psi_comp r p ha]
  exact le_psi r (psi_le_one p ha)

theorem psi_inverse_denominator (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    1 - (q : ℝ) * (1 - psi q a) = 1 / (1 + (q : ℝ) * (1 - a)) := by
  have hd := ne_of_gt (psi_denominator_pos q ha)
  rw [one_sub_psi]
  field_simp [hd]
  ring

theorem psi_inverse_denominator_pos (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    0 < 1 - (q : ℝ) * (1 - psi q a) := by
  rw [psi_inverse_denominator q ha]
  exact one_div_pos.mpr (psi_denominator_pos q ha)

theorem psi_inverse (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    1 - (1 - psi q a) / (1 - (q : ℝ) * (1 - psi q a)) = a := by
  rw [psi_inverse_denominator q ha, one_sub_psi]
  have hd := ne_of_gt (psi_denominator_pos q ha)
  rw [div_div_div_cancel_right₀ hd]
  simp

theorem psi_one_parameter {a : ℝ} (ha : a ≤ 1) :
    psi 1 a = 1 / (2 - a) := by
  have hd : 2 - a ≠ 0 := by linarith
  simp only [psi, Nat.cast_one]
  rw [show (1 : ℝ) + 1 * (1 - a) = 2 - a by ring, one_sub_div hd]
  congr 1
  ring

/-- The strict threshold used when embedding an attached copy inside a pair-neighborhood. -/
theorem psi_one_lt_iff {a b : ℝ} (ha : a ≤ 1) (hb : 0 < b) :
    psi 1 a < b ↔ a < 2 - 1 / b := by
  have hd : 0 < 2 - a := by linarith
  rw [psi_one_parameter ha, div_lt_iff₀ hd]
  constructor
  · intro h
    have h' : 1 / b < 2 - a := (div_lt_iff₀ hb).mpr (by nlinarith)
    linarith
  · intro h
    have h' : 1 / b < 2 - a := by linarith
    have h'' := (div_lt_iff₀ hb).mp h'
    nlinarith

/-- Ψ_q is continuous at each input in its density domain. -/
theorem continuousAt_psi (q : ℕ) {a : ℝ} (ha : a ≤ 1) :
    ContinuousAt (psi q) a := by
  unfold psi
  exact continuousAt_const.sub ((continuousAt_const.sub continuousAt_id).div
    (continuousAt_const.add (continuousAt_const.mul
      (continuousAt_const.sub continuousAt_id)))
    (ne_of_gt (psi_denominator_pos q ha)))

theorem continuousOn_psi (q : ℕ) : ContinuousOn (psi q) (Set.Iic (1 : ℝ)) := by
  intro a ha
  exact (continuousAt_psi q ha).continuousWithinAt

theorem continuousOn_psi_Icc (q : ℕ) :
    ContinuousOn (psi q) (Set.Icc (0 : ℝ) 1) :=
  (continuousOn_psi q).mono (fun _ h => h.2)

theorem psi_at_zero (q : ℕ) : psi q 0 = (q : ℝ) / (q + 1) := by
  have hd : (q : ℝ) + 1 ≠ 0 := by positivity
  dsimp [psi]
  norm_num
  field_simp [hd]
  ring

/-- The numerical family used in the F_{3,2} application. -/
theorem psi_one_third_general (q : ℕ) :
    psi q (1 / 3) = (2 * (q : ℝ) + 1) / (2 * (q : ℝ) + 3) := by
  have hd : 2 * (q : ℝ) + 3 ≠ 0 := by positivity
  have hden : 1 + (q : ℝ) * (1 - 1 / 3) = (2 * (q : ℝ) + 3) / 3 := by ring
  unfold psi
  rw [hden,show (1 : ℝ) - 1 / 3 = 2 / 3 by norm_num]
  rw [div_div_div_cancel_right₀ (show (3 : ℝ) ≠ 0 by norm_num),one_sub_div hd]
  congr 1
  ring

theorem psi_one_third : psi 1 (1 / 3) = 3 / 5 := by norm_num [psi]

theorem psi_one_zero : psi 1 0 = 1 / 2 := by norm_num [psi]

end SingletonTransfer
