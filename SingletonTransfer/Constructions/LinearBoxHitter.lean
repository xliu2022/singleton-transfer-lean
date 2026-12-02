module

public import SingletonTransfer.Constructions.LinearHitterBoxes

/-!
# A finite linear relation meeting every large box

The order is explicit. Independent uniform tuples supply many hits in every
large box. Deleting every index involved in a double-coordinate collision
leaves a linear relation and preserves at least one hit in each box.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.LinearBoxHitter

open Finset SamplingProbability Classical

def collisionBudget (s f : ℕ) : ℕ := 4 * (sampleMultiplier s f)^2 * s^2

theorem exists_good_sample {s n f : ℕ} (hs : 0 < s) (hn : 0 < n) (hf : 0 < f)
    (hsize : 8 * sampleMultiplier s f * s^2 * f^s < n) :
    ∃ x : Fin (sampleMultiplier s f * n) → Fin s → Fin n,
      (conflictPairs x).card < collisionBudget s f ∧
      ∀ A, LargeBox f A → collisionBudget s f < boxHitCount A x := by
  let C := sampleMultiplier s f
  let t : ℝ := collisionBudget s f
  let : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hC : 0 < C := sampleMultiplier_pos hf
  have hCr : (0 : ℝ) < C := Nat.cast_pos.mpr hC
  have hsr : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hnr : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hfr : (0 : ℝ) < f := Nat.cast_pos.mpr hf
  have ht : 0 < t := by
    change 0 < ((4 * C^2 * s^2 : ℕ) : ℝ)
    positivity
  have hconf := finiteProb_many_conflicts (I := Fin (C*n)) (J := Fin s) (V := Fin n) ht
  have hcancel : ((Fintype.card (Fin (C*n)) : ℝ)^2 *
      (Fintype.card (Fin s) : ℝ)^2 / (Fintype.card (Fin n) : ℝ)^2) / t = 1/4 := by
    dsimp [t, collisionBudget]
    simp only [Fintype.card_fin, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
    change (((C : ℝ) * n)^2 * (s : ℝ)^2 / (n : ℝ)^2) /
      (4 * (C : ℝ)^2 * (s : ℝ)^2) = 1/4
    field_simp
  rw [hcancel] at hconf
  have hbox := finiteProb_some_sparse_box (s := s) hn hf
  have hor := finiteProb_or_le
    (fun x : Fin (C*n) → Fin s → Fin n => ∃ A, SparseBox f A x)
    (fun x : Fin (C*n) → Fin s → Fin n => t ≤ ((conflictPairs x).card : ℝ))
  have hprob : finiteProb (fun x : Fin (C*n) → Fin s → Fin n =>
      (∃ A, SparseBox f A x) ∨ t ≤ ((conflictPairs x).card : ℝ)) < 1 := by
    dsimp [C] at hor hconf ⊢
    linarith
  obtain ⟨x,hx⟩ := exists_not_of_finiteProb_lt_one _ hprob
  have hcx : ((conflictPairs x).card : ℝ) < t :=
    lt_of_not_ge (fun h => hx (Or.inr h))
  refine ⟨x, ?_, ?_⟩
  · dsimp [t] at hcx
    exact_mod_cast hcx
  · intro A hA
    have hhit : (C*n : ℝ) / (2 * (f : ℝ)^s) < (boxHitCount A x : ℝ) := by
      apply lt_of_not_ge
      intro hh
      exact hx (Or.inl ⟨A, hA, by simpa [Nat.cast_mul] using hh⟩)
    have hsizeR : (8 : ℝ) * C * (s : ℝ)^2 * (f : ℝ)^s < n := by
      exact_mod_cast hsize
    have hthreshold : t < (C*n : ℝ) / (2 * (f : ℝ)^s) := by
      apply (lt_div_iff₀ (by positivity : (0 : ℝ) < 2 * (f : ℝ)^s)).mpr
      change (collisionBudget s f : ℝ) * (2 * (f : ℝ)^s) < (C : ℝ) * n
      calc
        _ = (C : ℝ) * (8 * C * (s : ℝ)^2 * (f : ℝ)^s) := by
          simp only [collisionBudget, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_pow]
          change 4 * (C : ℝ)^2 * (s : ℝ)^2 * (2 * (f : ℝ)^s) = _
          ring
        _ < _ := mul_lt_mul_of_pos_left hsizeR hCr
    have hh := hthreshold.trans hhit
    dsimp [t] at hh
    exact_mod_cast hh

def IsHitter {s n : ℕ} (f : ℕ) (R : Finset (Fin s → Fin n)) : Prop :=
  (∀ x ∈ R, ∀ y ∈ R, x ≠ y → (agreement x y).card ≤ 1) ∧
  (∀ A : Fin s → Finset (Fin n), LargeBox f A → ∃ x ∈ R, ∀ i, x i ∈ A i)

theorem exists_hitter_of_order {s n f : ℕ} (hs : 0 < s) (hn : 0 < n) (hf : 0 < f)
    (hsize : 8 * sampleMultiplier s f * s^2 * f^s < n) :
    ∃ R : Finset (Fin s → Fin n), IsHitter f R := by
  obtain ⟨x,hconf,hboxes⟩ := exists_good_sample hs hn hf hsize
  refine ⟨(survivingIndices x).image x, ?_, ?_⟩
  · intro a ha b hb hab
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,rfl⟩ := mem_image.mp hb
    exact surviving_agreement_le_one x hi hj (fun hij => hab (congrArg x hij))
  · intro A hA
    obtain ⟨i,hi,hBi⟩ := exists_surviving_hit x (Fintype.piFinset A)
      (hconf.trans (hboxes A hA))
    exact ⟨x i, mem_image.mpr ⟨i,hi,rfl⟩, Fintype.mem_piFinset.mp hBi⟩

/-- An explicit positive order divisible by the desired box denominator. -/
def hitterOrder (s f : ℕ) : ℕ :=
  f * (8 * sampleMultiplier s f * s^2 * f^s + 1)

theorem hitterOrder_pos {s f : ℕ} (hf : 0 < f) : 0 < hitterOrder s f := by
  unfold hitterOrder
  positivity

theorem dvd_hitterOrder (s f : ℕ) : f ∣ hitterOrder s f := dvd_mul_right _ _

theorem hitterOrder_large {s f : ℕ} (hf : 0 < f) :
    8 * sampleMultiplier s f * s^2 * f^s < hitterOrder s f := by
  unfold hitterOrder
  have hh := Nat.mul_le_mul_right (8 * sampleMultiplier s f * s^2 * f^s + 1) hf
  simpa using lt_of_lt_of_le (Nat.lt_succ_self _) hh

theorem exists_hitter_at_explicit_order {s f : ℕ} (hs : 0 < s) (hf : 0 < f) :
    ∃ R : Finset (Fin s → Fin (hitterOrder s f)), IsHitter f R :=
  exists_hitter_of_order hs (hitterOrder_pos hf) hf (hitterOrder_large hf)

/-- Actual finite linear tuples hitting every box whose coordinate sets
have size at least one `f`-th of their part. -/
theorem exists_linear_box_hitter {s f : ℕ} (hs : 2 ≤ s) (hf : 1 ≤ f) :
    ∃ n : ℕ, 0 < n ∧ f ∣ n ∧ ∃ R : Finset (Fin s → Fin n),
      (∀ x ∈ R, ∀ y ∈ R, x ≠ y →
        (univ.filter (fun i => x i = y i)).card ≤ 1) ∧
      (∀ A : Fin s → Finset (Fin n), (∀ i, n ≤ f * (A i).card) →
        ∃ x ∈ R, ∀ i, x i ∈ A i) := by
  obtain ⟨R,hR⟩ := exists_hitter_at_explicit_order (show 0 < s by omega) hf
  exact ⟨hitterOrder s f, hitterOrder_pos hf, dvd_hitterOrder s f, R, hR⟩

end SingletonTransfer.LinearBoxHitter
