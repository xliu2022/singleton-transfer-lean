module

public import SingletonTransfer.Regularity.ComplexCountingTests
public import SingletonTransfer.Regularity.AmplificationParameters

/-!
# Common finite test counts

Repeating the first witness pads any positive face-test count. Individual
amplification budgets retain their individual counts; one larger regularity
count supplies all of those tests simultaneously.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

namespace FacePartition

variable {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k q r : ℕ}

/-- Padding with copies of the first witness preserves the actual test. -/
theorem FaceTest.mono_count {e : Face k I} {B : Finset (LocalVertices V e.val)}
    (h : FaceTest q e B) (hq : 0 < q) (hqr : q ≤ r) : FaceTest r e B := by
  obtain ⟨S, hS⟩ := h
  let f (j : Fin r) : Fin q := if hj : j.val < q then ⟨j.val, hj⟩ else ⟨0, hq⟩
  refine ⟨fun X j => S X (f j), ?_⟩
  rw [← hS]
  ext a
  simp only [mem_witnessUnion]
  constructor
  · rintro ⟨j, hj⟩
    exact ⟨f j, hj⟩
  · rintro ⟨j, hj⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hqr⟩, ?_⟩
    have hf : f ⟨j.val, lt_of_lt_of_le j.isLt hqr⟩ = j := by
      simp only [f, dite_eq_left j.isLt]
    simpa only [hf] using hj

/-- Regularity at the common larger count gives regularity at every
positive requested smaller count, without changing the error. -/
theorem regularOn_faceTest_of_le {e : Face k I}
    {E Ω : Finset (LocalVertices V e.val)} {d δ : ℝ}
    (h : RegularOn E Ω (FaceTest r e) d δ) (hq : 0 < q) (hqr : q ≤ r) :
    RegularOn E Ω (FaceTest q e) d δ :=
  h.mono_tests fun _ hB => hB.mono_count hq hqr

theorem discrepancyOn_faceTest_of_le {e : Face k I}
    {E Ω : Finset (LocalVertices V e.val)} {d δ : ℝ}
    (h : DiscrepancyOn E Ω (FaceTest r e) d δ) (hq : 0 < q) (hqr : q ≤ r) :
    DiscrepancyOn E Ω (FaceTest q e) d δ :=
  fun B hB hBΩ => h B (hB.mono_count hq hqr) hBΩ

end FacePartition

/-- A finite family of later density scales admits individual valid
amplification counts, all bounded by a common positive count. The same
top tolerance `ε²/4` works for the whole family, including an empty family. -/
theorem exists_bounded_union_amplification_counts
    {J : Type u} [Fintype J] {ε : ℝ} (hε : 0 < ε)
    (μ : J → ℝ) (hμ : ∀ j, 0 < μ j) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ q : J → ℕ, ∀ j,
      0 < q j ∧ q j ≤ Q ∧
        (ε ^ 2 / 4) / (q j : ℝ) + ((q j : ℝ) - 1) * (μ j) ^ 2 ≤ ε * μ j := by
  choose q hq hbudget using fun j => exists_union_amplification_count hε (hμ j)
  refine ⟨(∑ j, q j) + 1, Nat.succ_pos _, q, fun j => ⟨hq j, ?_, hbudget j⟩⟩
  have hle : q j ≤ ∑ i, q i :=
    Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)
  omega

/-- The common top error is chosen before both the finite family and all
of its positive density scales. Only the test counts depend on them. -/
theorem exists_top_tolerance_for_finite_amplification {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (J : Type u) [Fintype J] (μ : J → ℝ),
      (∀ j, 0 < μ j) → ∃ Q : ℕ, 0 < Q ∧ ∃ q : J → ℕ, ∀ j,
        0 < q j ∧ q j ≤ Q ∧
          δ / (q j : ℝ) + ((q j : ℝ) - 1) * (μ j) ^ 2 ≤ ε * μ j :=
  ⟨ε ^ 2 / 4, by positivity,
    fun _ _ μ hμ => exists_bounded_union_amplification_counts hε μ hμ⟩

/-- A density floor supplies the top product budget. The empty family
requires no per-face error expenditure. -/
theorem top_amplification_budget_of_density_floor
    {J : Type u} [DecidableEq J] (T : Finset J) (d : J → ℝ)
    {dmin : ℝ} (hdmin : 0 ≤ dmin) (hd : ∀ j ∈ T, dmin ≤ d j) :
    2 * (T.card : ℝ) * (dmin ^ T.card / (8 * (T.card : ℝ))) ≤
      (∏ j ∈ T, d j) / 4 := by
  have hprod : dmin ^ T.card ≤ ∏ j ∈ T, d j := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => hdmin) hd
  by_cases hT : T.card = 0
  · have he : T = ∅ := Finset.card_eq_zero.mp hT
    simp [he]
  · have ht : (T.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hT
    have heq : 2 * (T.card : ℝ) * (dmin ^ T.card / (8 * (T.card : ℝ))) =
        dmin ^ T.card / 4 := by field_simp; ring
    rw [heq]
    exact div_le_div_of_nonneg_right hprod (by norm_num)

/-- A strictly positive common per-face budget exists even when the top
family is empty. Its choice uses only the number of top faces and their
positive density floor, before any lower densities are supplied. -/
theorem exists_positive_top_amplification_budget
    {J : Type u} [DecidableEq J] (T : Finset J) {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ d : J → ℝ, (∀ j ∈ T, dmin ≤ d j) →
      2 * (T.card : ℝ) * ε ≤ (∏ j ∈ T, d j) / 4 := by
  let ε : ℝ := dmin ^ T.card / (8 * ((T.card : ℝ) + 1))
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨ε, hε, fun d hd => ?_⟩
  have hprod : dmin ^ T.card ≤ ∏ j ∈ T, d j := by
    simpa only [Finset.prod_const] using
      Finset.prod_le_prod₀ (fun _ _ => hdmin.le) hd
  have heq : ε * (8 * ((T.card : ℝ) + 1)) = dmin ^ T.card := by
    exact div_mul_cancel₀ _ (by positivity)
  nlinarith only [heq, hprod, hε.le]

end SingletonTransfer.Regularity
