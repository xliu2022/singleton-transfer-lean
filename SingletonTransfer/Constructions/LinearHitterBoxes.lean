module

public import SingletonTransfer.Density.SamplingProbability
public import SingletonTransfer.Constructions.LinearHitterCounts
public import Mathlib.Data.Fintype.Powerset

/-! A simultaneous lower bound for hits in every large Cartesian box. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.LinearBoxHitter

open Finset SamplingProbability Classical
open scoped BigOperators

def LargeBox {s n : ℕ} (f : ℕ) (A : Fin s → Finset (Fin n)) : Prop :=
  ∀ i, n ≤ f * (A i).card

def boxHitCount {s n L : ℕ} (A : Fin s → Finset (Fin n))
    (x : Fin L → Fin s → Fin n) : ℕ :=
  (univ.filter (fun i => x i ∈ Fintype.piFinset A)).card

theorem largeBox_density {s n f : ℕ} (hn : 0 < n) (hf : 0 < f)
    (A : Fin s → Finset (Fin n)) (hA : LargeBox f A) :
    1 / (f : ℝ)^s ≤ ((Fintype.piFinset A).card : ℝ) /
      Fintype.card (Fin s → Fin n) := by
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfr : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have hi : ∀ i, 1 / (f : ℝ) ≤ ((A i).card : ℝ) / n := by
    intro i
    apply (div_le_div_iff₀ hfr hnr).mpr
    simpa [mul_comm] using (show (n : ℝ) ≤ f * (A i).card by exact_mod_cast hA i)
  have hp := prod_le_prod₀ (s := (univ : Finset (Fin s)))
    (f := fun _ => 1 / (f : ℝ)) (g := fun i => ((A i).card : ℝ) / n)
    (fun _ _ => by positivity) (fun i _ => hi i)
  simpa [Fintype.card_piFinset, Fintype.card_fun, Nat.cast_prod,
    prod_div_distrib, div_pow] using hp

def SparseBox {s n L : ℕ} (f : ℕ) (A : Fin s → Finset (Fin n))
    (x : Fin L → Fin s → Fin n) : Prop :=
  LargeBox f A ∧ (boxHitCount A x : ℝ) ≤ (L : ℝ) / (2 * (f : ℝ)^s)

theorem finiteProb_sparse_box {s n f L : ℕ} (hn : 0 < n) (hf : 0 < f)
    (hL : 0 < L) (A : Fin s → Finset (Fin n)) :
    finiteProb (SparseBox (L := L) f A) ≤
      Real.exp (-(L : ℝ) / (2 * ((f : ℝ)^s)^2)) := by
  classical
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  by_cases hA : LargeBox f A
  · have hd := largeBox_density hn hf A hA
    have hLr : (0 : ℝ) < L := Nat.cast_pos.mpr hL
    have hfr : (0 : ℝ) < f := Nat.cast_pos.mpr hf
    have hfp : (f : ℝ)^s ≠ 0 := ne_of_gt (pow_pos hfr s)
    have hsub : finiteProb (SparseBox (L := L) f A) ≤
        finiteProb (fun x : Fin L → Fin s → Fin n =>
          (L : ℝ) / (2 * (f : ℝ)^s) ≤
            (Fintype.card (Fin L) : ℝ) *
              ((Fintype.piFinset A).card / (Fintype.card (Fin s → Fin n) : ℝ)) -
            ((univ.filter (fun i => x i ∈ Fintype.piFinset A)).card : ℝ)) := by
      apply finiteProb_mono
      intro x hx
      have hm := mul_le_mul_of_nonneg_left hd hLr.le
      have hx' := hx.2
      change (boxHitCount A x : ℝ) ≤ (L : ℝ) / (2 * (f : ℝ)^s) at hx'
      simp only [Fintype.card_fin]
      change (L : ℝ) / (2 * (f : ℝ)^s) ≤
        (L : ℝ) * ((Fintype.piFinset A).card / (Fintype.card (Fin s → Fin n) : ℝ)) -
        (boxHitCount A x : ℝ)
      have he : (L : ℝ) * (1 / (f : ℝ)^s) = 2 * ((L : ℝ) / (2 * (f : ℝ)^s)) := by ring
      rw [he] at hm
      linarith
    have ht := finiteProb_hits_lower_tail (ι := Fin L) (Fintype.piFinset A)
      (r := (L : ℝ) / (2 * (f : ℝ)^s)) (by positivity)
    have he : -2 * ((L : ℝ) / (2 * (f : ℝ)^s))^2 /
        Fintype.card (Fin L) = -(L : ℝ) / (2 * ((f : ℝ)^s)^2) := by
      simp only [Fintype.card_fin]
      field_simp
    rw [he] at ht
    exact hsub.trans ht
  · have hempty : univ.filter (SparseBox (L := L) f A) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact hA (mem_filter.mp hx).2.1
    rw [finiteProb, hempty]
    simpa using (Real.exp_pos (-(L : ℝ) / (2 * ((f : ℝ)^s)^2))).le

/-- A linear number of draws is enough for all boxes simultaneously. -/
def sampleMultiplier (s f : ℕ) : ℕ := 8 * (s+1) * f^(2*s)

theorem sampleMultiplier_pos {s f : ℕ} (hf : 0 < f) : 0 < sampleMultiplier s f := by
  unfold sampleMultiplier
  positivity

theorem finiteProb_some_sparse_box {s n f : ℕ} (hn : 0 < n) (hf : 0 < f) :
    finiteProb (fun x : Fin (sampleMultiplier s f * n) → Fin s → Fin n =>
      ∃ A, SparseBox f A x) < 1/4 := by
  classical
  let C := sampleMultiplier s f
  have hC : 0 < C := sampleMultiplier_pos hf
  have hprob := finiteProb_exists_le
    (fun A : Fin s → Finset (Fin n) => SparseBox (L := C*n) f A)
  have hsum : (∑ A : Fin s → Finset (Fin n), finiteProb (SparseBox (L := C*n) f A)) ≤
      (Fintype.card (Fin s → Finset (Fin n)) : ℝ) *
        Real.exp (-(C*n : ℝ) / (2 * ((f : ℝ)^s)^2)) := by
    simpa [sum_const, nsmul_eq_mul, Nat.cast_mul] using
      sum_le_sum (s := (univ : Finset (Fin s → Finset (Fin n))))
        (fun A _ => finiteProb_sparse_box hn hf (Nat.mul_pos hC hn) A)
  have hc : (Fintype.card (Fin s → Finset (Fin n)) : ℝ) ≤ Real.exp ((s : ℝ)*n) := by
    have htwo : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
    have hp := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) htwo (n*s)
    simpa [Fintype.card_fun, Fintype.card_finset, ← pow_mul, ← Real.exp_nat_mul,
      mul_comm] using hp
  have hcancel : -(C*n : ℝ) / (2 * ((f : ℝ)^s)^2) = -4 * (s+1) * n := by
    have hfr : (0 : ℝ) < f := Nat.cast_pos.mpr hf
    have hfp : (f : ℝ)^s ≠ 0 := ne_of_gt (pow_pos hfr s)
    dsimp [C, sampleMultiplier]
    simp only [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one,
      Nat.cast_pow, mul_comm 2 s, pow_mul]
    field_simp
    ring
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hsn : (0 : ℝ) ≤ s*n := mul_nonneg (Nat.cast_nonneg s) (Nat.cast_nonneg n)
  have hexp : Real.exp ((s : ℝ)*n) *
      Real.exp (-(C*n : ℝ) / (2 * ((f : ℝ)^s)^2)) ≤ Real.exp (-4) := by
    rw [hcancel, ← Real.exp_add]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hquarter : Real.exp (-4 : ℝ) < 1/4 := by
    have hp := Real.exp_pos (-4 : ℝ)
    have hfour : (4 : ℝ) < Real.exp 4 := by linarith [Real.add_one_le_exp 4]
    have he : Real.exp (-4 : ℝ) * Real.exp 4 = 1 := by rw [← Real.exp_add]; norm_num
    nlinarith
  exact lt_of_le_of_lt (hprob.trans (hsum.trans
    ((mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans hexp))) hquarter

end SingletonTransfer.LinearBoxHitter
