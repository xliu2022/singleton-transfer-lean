module

public import SingletonTransfer.Regularity.UniformColourApproximation
public import SingletonTransfer.Regularity.LowerErrorBudget
public import SingletonTransfer.Regularity.ScheduledFaceBound
public import SingletonTransfer.Regularity.CommonFaceTestCounts

/-!
# Colour approximation at final parameter schedules

The number of new colours, its divisibility, and the decoding loss can be
fixed before either the test count or the output regularity tolerance is
specified. The boundary-volume floor may also be chosen afterwards.

For any bounded finite vector of possible final parameters, one common
source test count, one positive source tolerance, and one order threshold
work for every vector in the box. The requested output tests, errors, and
alphabet sizes are evaluated at the actual selected vector. This supplies
uniform local choices; constructing a host hierarchy with the source
regularity remains a separate step.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

/-- The source error depends only on the old and new colour counts and
the desired output error. The rank, index set, number of tests, and actual
boundary-volume floor can all be supplied afterwards; only the order
cutoff depends on those later parameters. -/
theorem exists_source_error_before_test_and_boundary
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k s : ℕ) (I : Type u) [Fintype I] [LinearOrder I], 1 ≤ k →
        ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) ≤ n) →
            ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
              ρ * (n : ℝ) ^ k ≤ Ω.card → ∀ f : Ω → Fin c,
                (∀ i, RegularOn (cell Ω f i) Ω (FaceTest s e)
                  (relativeDensity (cell Ω f i) Ω) δ) →
                ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
                  (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
                  (∀ j, RegularOn (cell Ω g j) Ω (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
                  (∀ j, (cell Ω g j).Nonempty) ∧
                  ((changedLabels f (decode ∘ g)).card : ℝ) ≤
                    (2 * c / M : ℝ) * Ω.card := by
  let B : ℝ := (c : ℝ) * ((M : ℝ) + 2) + 1
  have hB : 0 < B := by dsimp only [B]; positivity
  let δ : ℝ := γ ^ 2 / (2 * B)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hγ) (by positivity)
  have heq : δ * (2 * B) = γ ^ 2 :=
    div_mul_cancel₀ _ (by positivity : 2 * B ≠ 0)
  have hbudget : (c : ℝ) * (((M : ℝ) + 1) * δ + δ) + δ ≤ γ ^ 2 := by
    have hid : (c : ℝ) * (((M : ℝ) + 1) * δ + δ) + δ = B * δ := by
      dsimp only [B]
      ring
    rw [hid]
    nlinarith only [heq, sq_nonneg γ]
  refine ⟨δ, hδ, ?_⟩
  intro k s I instI instOrder hk ρ hρ
  obtain ⟨N, hN, h⟩ := exists_colour_approximation_face_budget.{u, v}
    k c M s I hk hc hM hδ hρ
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize e Ω hlarge f hreg
  exact h n hn V hsize e Ω hlarge f δ γ hδ.le hγ hbudget hreg

/-- After the loss and divisibility fix the new colour count, an arbitrary
output error fixes the source error before even the rank, index set, test
count, or boundary-volume floor are supplied. -/
theorem exists_colour_count_and_source_error_before_tests
    (c M₀ D : ℕ) (hc : 0 < c) (hD : 0 < D) {ν : ℝ} (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧
      ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧
        ∀ (k s : ℕ) (I : Type u) [Fintype I] [LinearOrder I], 1 ≤ k →
          ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) ≤ n) →
              ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
                ρ * (n : ℝ) ^ k ≤ Ω.card → ∀ f : Ω → Fin c,
                  (∀ i, RegularOn (cell Ω f i) Ω (FaceTest s e)
                    (relativeDensity (cell Ω f i) Ω) δ) →
                  ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
                    (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
                    (∀ j, RegularOn (cell Ω g j) Ω (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
                    (∀ j, (cell Ω g j).Nonempty) ∧
                    ((changedLabels f (decode ∘ g)).card : ℝ) ≤ ν * Ω.card := by
  obtain ⟨M, hM, hM₀, hdiv, hbudget, _⟩ :=
    exists_colourPacking_parameters_divisible c M₀ D hD hν
  have hratio : (2 * c / M : ℝ) ≤ ν := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    simpa only [mul_comm ν] using hbudget
  refine ⟨M, hM, hM₀, hdiv, ?_⟩
  intro γ hγ
  obtain ⟨δ, hδ, h⟩ :=
    exists_source_error_before_test_and_boundary.{u, v} c M hc hM hγ
  refine ⟨δ, hδ, ?_⟩
  intro k s I instI instOrder hk ρ hρ
  obtain ⟨N, hN, hNspec⟩ := h k s I hk ρ hρ
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize e Ω hlarge f hreg
  obtain ⟨g, decode, hsize', hregular, hnonempty, hedit⟩ :=
    hNspec n hn V hsize e Ω hlarge f hreg
  exact ⟨g, decode, hsize', hregular, hnonempty,
    hedit.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))⟩

/-- New colour counts are chosen before all later test, boundary-volume,
and output-error requests. In particular, the latter may be evaluated at
the actual chosen count, without any monotonicity assumption. -/
theorem exists_colour_count_before_test_and_error
    (k c M₀ D : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (hc : 0 < c) (hD : 0 < D)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧
      ∀ (s : ℕ) (ρ γ : ℝ), 0 < ρ → 0 < γ →
        ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) ≤ n) →
            ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
              ρ * (n : ℝ) ^ k ≤ Ω.card → ∀ f : Ω → Fin c,
                (∀ i, RegularOn (cell Ω f i) Ω (FaceTest s e)
                  (relativeDensity (cell Ω f i) Ω) δ) →
                ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
                  (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
                  (∀ j, RegularOn (cell Ω g j) Ω (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
                  (∀ j, (cell Ω g j).Nonempty) ∧
                  ((changedLabels f (decode ∘ g)).card : ℝ) ≤ ν * Ω.card := by
  obtain ⟨M, hM, hM₀, hdiv, hbudget, _⟩ :=
    exists_colourPacking_parameters_divisible c M₀ D hD hν
  have hratio : (2 * c / M : ℝ) ≤ ν := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    simpa only [mul_comm ν] using hbudget
  refine ⟨M, hM, hM₀, hdiv, ?_⟩
  intro s ρ γ hρ hγ
  obtain ⟨δ, hδ, N, hN, h⟩ :=
    exists_equitable_regular_colour_approximation_bound.{u, v}
      k c M s I hk hc hM hρ hγ
  refine ⟨δ, hδ, N, hN, ?_⟩
  intro n hn V instV hsize e Ω hlarge f hreg
  obtain ⟨g, decode, hsize', hregular, hnonempty, hedit⟩ :=
    h n hn V hsize e Ω hlarge f hreg
  exact ⟨g, decode, hsize', hregular, hnonempty,
    hedit.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))⟩

/-- Arbitrary schedules of the final colour count may determine both the
tests and the error. The output meets those schedules at its own count. -/
theorem exists_final_count_colour_approximation
    (k c M₀ D : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (hc : 0 < c) (hD : 0 < D)
    (s : ℕ → ℕ) (ρ γ : ℕ → ℝ)
    (hρ : ∀ M, 0 < ρ M) (hγ : ∀ M, 0 < γ M)
    {ν : ℝ} (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧
      ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) ≤ n) →
          ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
            ρ M * (n : ℝ) ^ k ≤ Ω.card → ∀ f : Ω → Fin c,
              (∀ i, RegularOn (cell Ω f i) Ω (FaceTest (s M) e)
                (relativeDensity (cell Ω f i) Ω) δ) →
              ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
                (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
                (∀ j, RegularOn (cell Ω g j) Ω (FaceTest (s M) e)
                  (M : ℝ)⁻¹ (γ M)) ∧
                (∀ j, (cell Ω g j).Nonempty) ∧
                ((changedLabels f (decode ∘ g)).card : ℝ) ≤ ν * Ω.card := by
  obtain ⟨M, hM, hM₀, hdiv, h⟩ :=
    exists_colour_count_before_test_and_error.{u, v} k c M₀ D I hk hc hD hν
  exact ⟨M, hM, hM₀, hdiv, h (s M) (ρ M) (γ M) (hρ M) (hγ M)⟩

/-- A common source test count, error, and cutoff suffice for every final
parameter vector in a prescribed finite box. All requested output data
are evaluated at that vector, even for nonmonotone schedules. The common
source test count is chosen before the actual vector and actual colours. -/
theorem exists_box_uniform_colour_approximation
    (k t : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (A : Type w) [Fintype A] (hk : 1 ≤ k)
    (c M s : (A → ℕ) → ℕ) (ρ γ : (A → ℕ) → ℝ)
    (hc : ∀ a, 0 < c a) (hM : ∀ a, 0 < M a) (hs : ∀ a, 0 < s a)
    (hρ : ∀ a, 0 < ρ a) (hγ : ∀ a, 0 < γ a) :
    ∃ Q : ℕ, 0 < Q ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ a : A → ℕ, (∀ j, a j ≤ t) →
        s a ≤ Q ∧ ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) ≤ n) →
            ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
              ρ a * (n : ℝ) ^ k ≤ Ω.card → ∀ f : Ω → Fin (c a),
                (∀ i, RegularOn (cell Ω f i) Ω (FaceTest Q e)
                  (relativeDensity (cell Ω f i) Ω) δ) →
                ∃ (g : Ω → Fin (M a)) (decode : Fin (M a) → Fin (c a)),
                  (∀ j, (cell Ω g j).card = equitableTarget Ω.card (M a) j) ∧
                  (∀ j, RegularOn (cell Ω g j) Ω (FaceTest (s a) e)
                    (M a : ℝ)⁻¹ (γ a)) ∧
                  (∀ j, (cell Ω g j).Nonempty) ∧
                  ((changedLabels f (decode ∘ g)).card : ℝ) ≤
                    (2 * c a / M a : ℝ) * Ω.card := by
  choose δ hδ N hN h using fun a : A → ℕ =>
    exists_equitable_regular_colour_approximation_bound.{u, v}
      k (c a) (M a) (s a) I hk (hc a) (hM a) (hρ a) (hγ a)
  let Q : ℕ := max 1 (testScheduleBound s t)
  let δ₀ : ℝ := lowerErrorEnvelope δ t
  let N₀ : ℕ := max 1 (testScheduleBound N t)
  refine ⟨Q, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _),
    δ₀, lowerErrorEnvelope_pos δ hδ t,
    N₀, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  intro a ha
  have hsQ : s a ≤ Q :=
    (testSchedule_le s a ha).trans (Nat.le_max_right _ _)
  refine ⟨hsQ, ?_⟩
  intro n hn V instV hsize e Ω hlarge f hreg
  have hNa : N a ≤ n :=
    ((testSchedule_le N a ha).trans (Nat.le_max_right _ _)).trans hn
  apply h a n hNa V hsize e Ω hlarge f
  intro i
  exact (regularOn_faceTest_of_le (hreg i) (hs a) hsQ).mono_error
    (lowerErrorEnvelope_le δ a ha)

end SingletonTransfer.Regularity.RandomSplit
