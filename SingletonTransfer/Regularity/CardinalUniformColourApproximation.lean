module

public import SingletonTransfer.Regularity.CardinalUniformFaceSplit
public import SingletonTransfer.Regularity.UniformColourApproximation

/-!
# Colour approximation before the actual index type

The source tolerance is chosen from the colour counts and requested output
error. A later numerical index-cardinality bound, rank, test count, and volume
floor determine one cutoff for every actual index type satisfying that bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open FacePartition

universe u v

attribute [local instance] Classical.propDecidable

/-- The uniform concentration threshold gives actual equitable, regular
new colours and a quantitative approximation of all old colours. -/
theorem exists_cardinal_uniform_colour_approximation_face_budget
    (k c M s t : ℕ)
    (hk : 1 ≤ k) (hc : 0 < c) (hM : 0 < M)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧ ∀ (I : Type u) [Fintype I] [LinearOrder I],
      Fintype.card I ≤ t → ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
          ρ * (n : ℝ) ^ k ≤ Ω.card →
          ∀ (f : Ω → Fin c) (δ γ : ℝ), 0 ≤ δ → 0 < γ →
            (c : ℝ) * (((M : ℝ) + 1) * θ + δ) + θ ≤ γ ^ 2 →
            (∀ i, RegularOn (cell Ω f i) Ω (FaceTest s e)
              (relativeDensity (cell Ω f i) Ω) δ) →
            ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
              (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
              (∀ j, RegularOn (cell Ω g j) Ω (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
              (∀ j, (cell Ω g j).Nonempty) ∧
              ((changedLabels f (decode ∘ g)).card : ℝ) ≤
                (2 * c / M : ℝ) * Ω.card := by
  let θ₀ : ℝ := min θ 1
  have hθ₀ : 0 < θ₀ := lt_min hθ zero_lt_one
  obtain ⟨N, hN⟩ := exists_cardinal_uniform_face_split_budget.{u, v} k M s t hk hM hθ₀ hρ
  refine ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  intro I _ _ hI n hn V instV hsize e Ω hlarge f δ γ hδ hγ hbudget hreg
  have hnN : N ≤ n := (Nat.le_max_right _ _).trans hn
  obtain ⟨hΩ, hround, _⟩ := hN I hI n hnN V hsize e Ω Ω (Finset.Subset.refl _) hlarge
  have hMΩ : M ≤ Ω.card := by
    have hθΩ := mul_le_mul_of_nonneg_right (min_le_right θ 1)
      (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ Ω.card)
    have h := hround.trans (by simpa only [one_mul] using hθΩ)
    exact_mod_cast h
  have hone : (1 : ℝ) ≤ θ₀ * Ω.card :=
    (by exact_mod_cast hM : (1 : ℝ) ≤ M).trans hround
  have hbudget₀ : (c : ℝ) * (((M : ℝ) + 1) * θ₀ + δ) + θ₀ ≤ γ ^ 2 := by
    have hco : (0 : ℝ) ≤ (c : ℝ) * ((M : ℝ) + 1) + 1 := by positivity
    have hmono := mul_le_mul_of_nonneg_left (min_le_left θ 1) hco
    dsimp only [θ₀]
    nlinarith
  have hfailure (i : Fin c) (hi : (labelCell f i).Nonempty) :
      2 * (M : ℝ) * ((faceTestFamily (V := V) s e).card + 1) *
        Real.exp (-2 * (θ₀ * Ω.card) ^ 2 / (labelCell f i).card) < 1 := by
    have hi' : (cell Ω f i).Nonempty := by
      apply Finset.card_pos.mp
      rw [card_cell_labelCell]
      exact hi.card_pos
    have ht := (hN I hI n hnN V hsize e (cell Ω f i) Ω (cell_subset Ω f i) hlarge).2.2 hi'
    simpa only [card_cell_labelCell] using ht
  obtain ⟨g, decode, hnewsize, hedit, hregular, hnonempty⟩ :=
    exists_equitable_colour_approximation_regular Ω hΩ hc hM f
      (faceTestFamily (V := V) s e)
      (fun B hB _ => (mem_faceTestFamily s e B).mpr hB)
      hθ₀.le hδ hγ hone hreg hfailure hbudget₀
  refine ⟨g, decode, hnewsize, hregular, hnonempty hMΩ, ?_⟩
  exact (Nat.cast_le.mpr hedit).trans (colourPacking_bound_le_ratio hM le_rfl hMΩ)

/-- The source error depends only on the old and new colour counts and
the desired output error. The rank, index set, number of tests, and actual
boundary-volume floor can all be supplied afterwards; only the order
cutoff depends on those later parameters. -/
theorem exists_source_error_before_index_test_and_boundary
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k s t : ℕ), 1 ≤ k →
        ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, 0 < N ∧
          ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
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
  intro k s t hk ρ hρ
  obtain ⟨N, hN, h⟩ := exists_cardinal_uniform_colour_approximation_face_budget.{u, v}
    k c M s t hk hc hM hδ hρ
  refine ⟨N, hN, ?_⟩
  intro I _ _ hI n hn V instV hsize e Ω hlarge f hreg
  exact h I hI n hn V hsize e Ω hlarge f δ γ hδ.le hγ hbudget hreg

/-- After the loss and divisibility fix the new colour count, an arbitrary
output error fixes the source error before even the rank, index-cardinality bound, test
count, or boundary-volume floor are supplied. -/
theorem exists_colour_count_and_source_error_before_index_tests
    (c M₀ D : ℕ) (hc : 0 < c) (hD : 0 < D) {ν : ℝ} (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧
      ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧
        ∀ (k s t : ℕ), 1 ≤ k →
          ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, 0 < N ∧
          ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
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
    exists_source_error_before_index_test_and_boundary.{u, v} c M hc hM hγ
  refine ⟨δ, hδ, ?_⟩
  intro k s t hk ρ hρ
  obtain ⟨N, hN, hNspec⟩ := h k s t hk ρ hρ
  refine ⟨N, hN, ?_⟩
  intro I _ _ hI n hn V instV hsize e Ω hlarge f hreg
  obtain ⟨g, decode, hsize', hregular, hnonempty, hedit⟩ :=
    hNspec I hI n hn V hsize e Ω hlarge f hreg
  exact ⟨g, decode, hsize', hregular, hnonempty,
    hedit.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))⟩

end SingletonTransfer.Regularity.RandomSplit
