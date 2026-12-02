module

public import SingletonTransfer.Regularity.UnionDiscrepancy
public import SingletonTransfer.Reduced.SamplingProducts
public import SingletonTransfer.Density.SamplingPair
public import SingletonTransfer.Weighted.Bonferroni

/-!
# Amplifying sparse tests by finite unions

The average discrepancy of a finite family of tests is controlled by
discrepancy on unions of `q` tests and the actual pair-intersection average.
Independent samples may repeat a test. All expectations are finite sums;
the diagonal pairs of test labels remain in the second moment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

namespace UnionAmplification

private theorem average_finset_sum {A : Type u} [Fintype A] {J : Type v}
    (S : Finset J) (f : A → J → ℝ) :
    average (fun a => ∑ j ∈ S, f a j) = ∑ j ∈ S, average (fun a => f a j) := by
  simp only [average, ← Finset.sum_div]
  rw [Finset.sum_comm]

private theorem average_mul_const {A : Type u} [Fintype A]
    (f : A → ℝ) (c : ℝ) : average (fun a => f a * c) = average f * c := by
  simp only [average, ← Finset.sum_mul]
  ring

private theorem average_const_mul {A : Type u} [Fintype A]
    (c : ℝ) (f : A → ℝ) : average (fun a => c * f a) = c * average f := by
  simp only [average, ← Finset.mul_sum]
  ring

private theorem abs_average_le {A : Type u} [Fintype A] (f : A → ℝ) :
    |average f| ≤ average (fun a => |f a|) := by
  rw [average, abs_div,
    abs_of_nonneg (Nat.cast_nonneg (Fintype.card A) : (0 : ℝ) ≤ _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem average_coordinate {J : Type u} [Fintype J] [DecidableEq J]
    {B : Type v} [Fintype B] [Nonempty B] (j : J) (f : B → ℝ) :
    average (fun s : J → B => f (s j)) = average f := by
  rw [← mean_pi_uniform_eq_average,
    WeightedKernel.mean_coordinate_lift (fun _ => isProbabilityWeight_uniformWeight),
    ← average_eq_mean]

private theorem average_pair_coordinates {J : Type u} [Fintype J] [DecidableEq J]
    {B : Type v} [Fintype B] [Nonempty B] {i j : J} (hij : i ≠ j)
    (f : B → B → ℝ) :
    average (fun s : J → B => f (s i) (s j)) =
      average (fun b => average (f b)) := by
  have h := average_equiv (SamplingProbability.splitPair (V := B) hij)
    (fun p : (B × B) × (SamplingProbability.Rest i j → B) => f p.1.1 p.1.2)
  change average (fun s : J → B => f (s i) (s j)) = _ at h
  rw [average_prod] at h
  simp only [average_const] at h
  rw [average_prod] at h
  exact h

variable {X : Type u} [Fintype X] [DecidableEq X]

private theorem indicator_sum (A : Finset X) :
    (∑ x : X, if x ∈ A then (1 : ℝ) else 0) = A.card := by
  simp

private theorem discrepancy_eq_sum (E A : Finset X) (d : ℝ) :
    discrepancy E A d =
      ∑ x : X, ((if x ∈ E then (1 : ℝ) else 0) - d) *
        (if x ∈ A then 1 else 0) := by
  have hpoint (x : X) :
      ((if x ∈ E then (1 : ℝ) else 0) - d) * (if x ∈ A then 1 else 0) =
        (if x ∈ E ∩ A then 1 else 0) - d * (if x ∈ A then 1 else 0) := by
    by_cases hE : x ∈ E <;> by_cases hA : x ∈ A <;> simp [hE, hA]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, indicator_sum, indicator_sum]
  rfl

/-- Repeated coverage is the only error when replacing a sum of test
discrepancies by the discrepancy of their union. The overlap sum counts
ordered distinct positions, hence the factor one half. -/
theorem abs_sum_discrepancy_sub_union_le
    {J : Type v} [Fintype J] (E : Finset X) (A : J → Finset X)
    {d : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) :
    |(∑ j, discrepancy E (A j) d) -
      discrepancy E (Finset.univ.biUnion A) d| ≤
      (1 / 2 : ℝ) *
        ∑ p ∈ (Finset.univ : Finset J).offDiag, ((A p.1 ∩ A p.2).card : ℝ) := by
  let U := Finset.univ.biUnion A
  let c (x : X) : ℝ := ∑ j : J, if x ∈ A j then 1 else 0
  let u (x : X) : ℝ := if x ∈ U then 1 else 0
  let g (x : X) : ℝ := (if x ∈ E then 1 else 0) - d
  have hg (x : X) : |g x| ≤ 1 := by
    dsimp only [g]
    split_ifs <;> apply abs_le.mpr <;> constructor <;> linarith [hd.1, hd.2]
  have hcu (x : X) : 0 ≤ c x - u x := by
    by_cases hx : x ∈ U
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      have hjle : (1 : ℝ) ≤ c x := by
        have h := Finset.single_le_sum
          (f := fun j : J => if x ∈ A j then (1 : ℝ) else 0)
          (fun j _ => by split_ifs <;> norm_num) (Finset.mem_univ j)
        simpa only [hj, ite_true, c] using h
      simpa only [u, hx, ite_true, sub_nonneg] using hjle
    · have hc : 0 ≤ c x := Finset.sum_nonneg fun j _ => by
        split_ifs <;> norm_num
      simpa only [u, hx, ite_false, sub_zero] using hc
  have hbon (x : X) :
      c x - u x ≤ (1 / 2 : ℝ) *
        ∑ p ∈ (Finset.univ : Finset J).offDiag,
          if x ∈ A p.1 ∩ A p.2 then (1 : ℝ) else 0 := by
    have h := WeightedKernel.pointwise_bonferroni (Finset.univ : Finset J)
      (fun j => x ∈ A j) (w := (1 : ℝ)) (by norm_num)
    have hp : (∑ i : J, ∑ j : J,
        if i ≠ j ∧ x ∈ A i ∧ x ∈ A j then (1 : ℝ) else 0) =
        ∑ p ∈ (Finset.univ : Finset J).offDiag,
          if x ∈ A p.1 ∩ A p.2 then (1 : ℝ) else 0 := by
      rw [← Finset.sum_product (f := fun p : J × J =>
        if p.1 ≠ p.2 ∧ x ∈ A p.1 ∧ x ∈ A p.2 then (1 : ℝ) else 0)]
      have hf : (Finset.univ : Finset J).offDiag =
          (Finset.univ ×ˢ Finset.univ).filter (fun p : J × J => p.1 ≠ p.2) := by
        ext p
        simp only [Finset.mem_offDiag, Finset.mem_filter, Finset.mem_product]
        tauto
      rw [hf, Finset.sum_filter]
      simp only [Finset.mem_inter]
      apply Finset.sum_congr rfl
      intro p _
      by_cases hp : p.1 = p.2 <;> simp [hp]
    have hc' : (∑ j : J,
        @ite ℝ (x ∈ A j) (Classical.propDecidable (x ∈ A j)) 1 0) = c x := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases hx : x ∈ A j <;> simp only [hx, ite_true, ite_false]
    rw [hc'] at h
    have h' : c x - (1 / 2 : ℝ) *
        (∑ i : J, ∑ j : J,
          if i ≠ j ∧ x ∈ A i ∧ x ∈ A j then (1 : ℝ) else 0) ≤ u x := by
      convert h using 1
      · congr 2
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        by_cases hp : i ≠ j ∧ x ∈ A i ∧ x ∈ A j <;> simp [hp]
      · simp only [u, U, Finset.mem_biUnion]
        split_ifs <;> rfl
    rw [hp] at h'
    linarith
  have heq : (∑ j, discrepancy E (A j) d) - discrepancy E U d =
      ∑ x : X, g x * (c x - u x) := by
    simp_rw [discrepancy_eq_sum]
    rw [Finset.sum_comm, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _
    simp only [c, u, g, Finset.mul_sum, mul_sub]
  have h := calc
    |(∑ j, discrepancy E (A j) d) - discrepancy E U d|
        = |∑ x : X, g x * (c x - u x)| := congrArg abs heq
    _ ≤ ∑ x : X, |g x * (c x - u x)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ x : X, (c x - u x) := by
      apply Finset.sum_le_sum
      intro x _
      rw [abs_mul, abs_of_nonneg (hcu x)]
      simpa only [one_mul] using mul_le_mul_of_nonneg_right (hg x) (hcu x)
    _ ≤ ∑ x : X, (1 / 2 : ℝ) *
        ∑ p ∈ (Finset.univ : Finset J).offDiag,
          if x ∈ A p.1 ∩ A p.2 then (1 : ℝ) else 0 :=
      Finset.sum_le_sum fun x _ => hbon x
    _ = (1 / 2 : ℝ) *
        ∑ p ∈ (Finset.univ : Finset J).offDiag, ((A p.1 ∩ A p.2).card : ℝ) := by
      rw [← Finset.mul_sum, Finset.sum_comm]
      simp only [indicator_sum]
  exact h

omit [Fintype X] in
/-- Exact expectation of intersections at distinct sample positions.
The two sampled labels themselves may coincide. -/
theorem average_sample_pair_intersections
    {B : Type v} [Fintype B] [Nonempty B] (A : B → Finset X)
    {q : ℕ} (hq : 0 < q) :
    average (fun s : Fin q → B =>
      ∑ p ∈ (Finset.univ : Finset (Fin q)).offDiag,
        ((A (s p.1) ∩ A (s p.2)).card : ℝ)) =
      (q : ℝ) * ((q : ℝ) - 1) *
        average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) := by
  rw [average_finset_sum]
  have heq : (∑ p ∈ (Finset.univ : Finset (Fin q)).offDiag,
      average (fun s : Fin q → B => ((A (s p.1) ∩ A (s p.2)).card : ℝ))) =
      ∑ _p ∈ (Finset.univ : Finset (Fin q)).offDiag,
        average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) := by
    apply Finset.sum_congr rfl
    intro p hp
    exact average_pair_coordinates (J := Fin q) (B := B) (i := p.1) (j := p.2)
      (Finset.mem_offDiag.mp hp).2.2 (fun b c => ((A b ∩ A c).card : ℝ))
  rw [heq, Finset.sum_const, nsmul_eq_mul]
  have hqq : q ≤ q * q := by
    simpa only [Nat.mul_one] using Nat.mul_le_mul_left q (Nat.succ_le_of_lt hq)
  have hc : (((Finset.univ : Finset (Fin q)).offDiag.card) : ℝ) =
      (q : ℝ) * ((q : ℝ) - 1) := by
    simp only [Finset.offDiag_card, Finset.card_univ, Fintype.card_fin,
      Nat.cast_sub hqq, Nat.cast_mul]
    ring
  rw [hc]

/-- The mean pair intersection is exactly the sum of squared point-coverage
probabilities. Diagonal label pairs are included in both sides. -/
theorem average_pair_intersection_eq_second_moment
    {B : Type v} [Fintype B] (A : B → Finset X) :
    average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) =
      ∑ x : X, (average (fun b => if x ∈ A b then (1 : ℝ) else 0)) ^ 2 := by
  let w (b : B) (x : X) : ℝ := if x ∈ A b then 1 else 0
  have hcard (b c : B) : ((A b ∩ A c).card : ℝ) = ∑ x : X, w b x * w c x := by
    rw [← indicator_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hb : x ∈ A b <;> by_cases hc : x ∈ A c <;> simp [w, hb, hc]
  simp_rw [hcard]
  calc
    _ = average (fun b => ∑ x : X, w b x * average (fun c => w c x)) := by
      congr 1
      funext b
      rw [average_finset_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact average_const_mul (w b x) (fun c => w c x)
    _ = ∑ x : X, average (fun b => w b x) * average (fun c => w c x) := by
      rw [average_finset_sum]
      apply Finset.sum_congr rfl
      intro x _
      exact average_mul_const (fun b => w b x) _
    _ = _ := by simp only [w, pow_two]

omit [Fintype X] in
/-- The same pair average with its exact squared cardinality denominator.
This identity also follows the zero-average convention for an empty label type. -/
theorem average_pair_intersection_eq_div_card_sq
    {B : Type v} [Fintype B] (A : B → Finset X) :
    average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) =
      (∑ b, ∑ c, ((A b ∩ A c).card : ℝ)) / (Fintype.card B : ℝ) ^ 2 := by
  simp only [average, ← Finset.sum_div, div_div, pow_two]

end UnionAmplification

variable {X : Type u} [Fintype X] [DecidableEq X]
  {B : Type v} [Fintype B] [Nonempty B]

/-- Union discrepancy amplifies the average of sparse one-tests. The
ambient set may be empty; only the sample length and label type must be
nonempty. No sign condition on the discrepancy parameter is needed. -/
theorem DiscrepancyOn.average_discrepancy_le_union_overlap
    {E Ω : Finset X} {test : Finset X → Prop} {d δ : ℝ} {q : ℕ}
    (h : DiscrepancyOn E Ω (IsTestUnion test q) d δ)
    (hq : 0 < q) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (A : B → Finset X) (hA : ∀ b, test (A b)) (hAΩ : ∀ b, A b ⊆ Ω) :
    |average (fun b => discrepancy E (A b) d)| ≤
      δ * (Ω.card : ℝ) / q + ((q : ℝ) - 1) / 2 *
        average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) := by
  have hs (s : Fin q → B) :
      |∑ j, discrepancy E (A (s j)) d| ≤ δ * (Ω.card : ℝ) +
        (1 / 2 : ℝ) * ∑ p ∈ (Finset.univ : Finset (Fin q)).offDiag,
          ((A (s p.1) ∩ A (s p.2)).card : ℝ) := by
    let U := Finset.univ.biUnion (fun j => A (s j))
    have hu : |discrepancy E U d| ≤ δ * (Ω.card : ℝ) := by
      apply h U ⟨fun j => A (s j), fun j => hA (s j), rfl⟩
      intro x hx
      obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hx
      exact hAΩ (s j) hj
    have ho := UnionAmplification.abs_sum_discrepancy_sub_union_le
      E (fun j => A (s j)) hd
    have ht := abs_sub_le (∑ j, discrepancy E (A (s j)) d)
      (discrepancy E U d) 0
    simp only [sub_zero] at ht
    exact (ht.trans (add_le_add ho hu)).trans_eq (add_comm _ _)
  have hm := (UnionAmplification.abs_average_le
    (fun s : Fin q → B => ∑ j, discrepancy E (A (s j)) d)).trans (average_mono hs)
  rw [average_add, average_const, UnionAmplification.average_const_mul,
    UnionAmplification.average_sample_pair_intersections A hq] at hm
  have hfirst : average (fun s : Fin q → B => ∑ j, discrepancy E (A (s j)) d) =
      (q : ℝ) * average (fun b => discrepancy E (A b) d) := by
    rw [UnionAmplification.average_finset_sum]
    calc
      _ = ∑ _j : Fin q, average (fun b => discrepancy E (A b) d) := by
        apply Finset.sum_congr rfl
        intro j _
        exact UnionAmplification.average_coordinate j (fun b => discrepancy E (A b) d)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  rw [hfirst, abs_mul, abs_of_pos hqR] at hm
  calc
    _ ≤ (δ * (Ω.card : ℝ) + (1 / 2 : ℝ) * ((q : ℝ) * ((q : ℝ) - 1) *
          average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))))) / q := by
      apply (le_div_iff₀ hqR).mpr
      simpa only [mul_comm (q : ℝ)] using hm
    _ = _ := by
      field_simp [ne_of_gt hqR]

/-- Explicit finite-sum form of union amplification. -/
theorem DiscrepancyOn.average_discrepancy_le_union_overlap_sum
    {E Ω : Finset X} {test : Finset X → Prop} {d δ : ℝ} {q : ℕ}
    (h : DiscrepancyOn E Ω (IsTestUnion test q) d δ)
    (hq : 0 < q) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (A : B → Finset X) (hA : ∀ b, test (A b)) (hAΩ : ∀ b, A b ⊆ Ω) :
    |average (fun b => discrepancy E (A b) d)| ≤
      δ * (Ω.card : ℝ) / q +
        ((q : ℝ) - 1) / (2 * (Fintype.card B : ℝ) ^ 2) *
          ∑ b, ∑ c, ((A b ∩ A c).card : ℝ) := by
  have hm := h.average_discrepancy_le_union_overlap hq hd A hA hAΩ
  rw [UnionAmplification.average_pair_intersection_eq_div_card_sq] at hm
  convert hm using 1
  ring

/-- A larger family may supply the second-moment bound. It need not be a
test family: pointwise containment alone controls every pair intersection. -/
theorem DiscrepancyOn.average_discrepancy_le_of_dominating_second_moment
    {E Ω : Finset X} {test : Finset X → Prop} {d δ κ : ℝ} {q : ℕ}
    (h : DiscrepancyOn E Ω (IsTestUnion test q) d δ)
    (hq : 0 < q) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (A L : B → Finset X) (hA : ∀ b, test (A b)) (hAΩ : ∀ b, A b ⊆ Ω)
    (hAL : ∀ b, A b ⊆ L b)
    (hmoment : (∑ x : X,
      (average (fun b => if x ∈ L b then (1 : ℝ) else 0)) ^ 2) ≤ κ) :
    |average (fun b => discrepancy E (A b) d)| ≤
      δ * (Ω.card : ℝ) / q + ((q : ℝ) - 1) / 2 * κ := by
  have hoverlap : average (fun b => average (fun c => ((A b ∩ A c).card : ℝ))) ≤ κ := by
    calc
      _ ≤ average (fun b => average (fun c => ((L b ∩ L c).card : ℝ))) := by
        apply average_mono
        intro b
        apply average_mono
        intro c
        exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter (hAL b) (hAL c))
      _ = _ := UnionAmplification.average_pair_intersection_eq_second_moment L
      _ ≤ κ := hmoment
  have hqone : (1 : ℝ) ≤ q := by exact_mod_cast Nat.succ_le_of_lt hq
  exact (h.average_discrepancy_le_union_overlap hq hd A hA hAΩ).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hoverlap
      (div_nonneg (sub_nonneg.mpr hqone) (by norm_num))))

/-- A direct second-moment form of union amplification. -/
theorem DiscrepancyOn.average_discrepancy_le_of_second_moment
    {E Ω : Finset X} {test : Finset X → Prop} {d δ κ : ℝ} {q : ℕ}
    (h : DiscrepancyOn E Ω (IsTestUnion test q) d δ)
    (hq : 0 < q) (hd : d ∈ Set.Icc (0 : ℝ) 1)
    (A : B → Finset X) (hA : ∀ b, test (A b)) (hAΩ : ∀ b, A b ⊆ Ω)
    (hmoment : (∑ x : X,
      (average (fun b => if x ∈ A b then (1 : ℝ) else 0)) ^ 2) ≤ κ) :
    |average (fun b => discrepancy E (A b) d)| ≤
      δ * (Ω.card : ℝ) / q + ((q : ℝ) - 1) / 2 * κ :=
  h.average_discrepancy_le_of_dominating_second_moment hq hd A A hA hAΩ
    (fun _ => Finset.Subset.refl _) hmoment

end SingletonTransfer.Regularity
