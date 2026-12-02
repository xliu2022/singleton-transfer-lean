module

public import SingletonTransfer.Regularity.ColourApproximationRegularity
public import SingletonTransfer.Regularity.ColourPackingBounds
public import SingletonTransfer.Regularity.EquitableFaceSplit

/-!
# Uniform regular approximation by equitable colours

After the number of new colours is fixed, one sufficiently small old
regularity error and one class-order threshold work for every actual
boundary and every regular old colouring. A decoding map changes at most
`2*c/M` of the actual assignments. The number of new colours can in turn
be chosen before the requested output regularity error.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open FacePartition

universe u v

attribute [local instance] Classical.propDecidable

/-- The uniform concentration threshold gives actual equitable, regular
new colours and a quantitative approximation of all old colours. -/
theorem exists_colour_approximation_face_budget
    (k c M s : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (hc : 0 < c) (hM : 0 < M)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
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
  obtain ⟨N, hN⟩ := exists_uniform_face_split_budget.{u, v} k M s I hk hM hθ₀ hρ
  refine ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  intro n hn V instV hsize e Ω hlarge f δ γ hδ hγ hbudget hreg
  have hnN : N ≤ n := (Nat.le_max_right _ _).trans hn
  obtain ⟨hΩ, hround, _⟩ := hN n hnN V hsize e Ω Ω (Finset.Subset.refl _) hlarge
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
    have ht := (hN n hnN V hsize e (cell Ω f i) Ω (cell_subset Ω f i) hlarge).2.2 hi'
    simpa only [card_cell_labelCell] using ht
  obtain ⟨g, decode, hnewsize, hedit, hregular, hnonempty⟩ :=
    exists_equitable_colour_approximation_regular Ω hΩ hc hM f
      (faceTestFamily (V := V) s e)
      (fun B hB _ => (mem_faceTestFamily s e B).mpr hB)
      hθ₀.le hδ hγ hone hreg hfailure hbudget₀
  refine ⟨g, decode, hnewsize, hregular, hnonempty hMΩ, ?_⟩
  exact (Nat.cast_le.mpr hedit).trans (colourPacking_bound_le_ratio hM le_rfl hMΩ)

/-- For fixed new colour count and desired regularity, the required source
error and the order threshold are chosen before every actual input. -/
theorem exists_equitable_regular_colour_approximation_bound
    (k c M s : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (hc : 0 < c) (hM : 0 < M)
    {ρ γ : ℝ} (hρ : 0 < ρ) (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
          ρ * (n : ℝ) ^ k ≤ Ω.card →
          ∀ f : Ω → Fin c,
            (∀ i, RegularOn (cell Ω f i) Ω (FaceTest s e)
              (relativeDensity (cell Ω f i) Ω) δ) →
            ∃ (g : Ω → Fin M) (decode : Fin M → Fin c),
              (∀ j, (cell Ω g j).card = equitableTarget Ω.card M j) ∧
              (∀ j, RegularOn (cell Ω g j) Ω (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
              (∀ j, (cell Ω g j).Nonempty) ∧
              ((changedLabels f (decode ∘ g)).card : ℝ) ≤
                (2 * c / M : ℝ) * Ω.card := by
  let A : ℝ := (c : ℝ) * ((M : ℝ) + 2) + 1
  have hA : 0 < A := by dsimp only [A]; positivity
  let δ : ℝ := γ ^ 2 / (2 * A)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hγ) (by positivity)
  have heq : δ * (2 * A) = γ ^ 2 := div_mul_cancel₀ _ (by positivity : 2 * A ≠ 0)
  have hbudget : (c : ℝ) * (((M : ℝ) + 1) * δ + δ) + δ ≤ γ ^ 2 := by
    have hid : (c : ℝ) * (((M : ℝ) + 1) * δ + δ) + δ = A * δ := by
      dsimp only [A]
      ring
    rw [hid]
    nlinarith only [heq, sq_nonneg γ]
  obtain ⟨N, hN, h⟩ := exists_colour_approximation_face_budget.{u, v}
    k c M s I hk hc hM hδ hρ
  refine ⟨δ, hδ, N, hN, ?_⟩
  intro n hn V instV hsize e Ω hlarge f hreg
  exact h n hn V hsize e Ω hlarge f δ γ hδ.le hγ hbudget hreg

/-- The desired decoding loss fixes the number of new colours, including
divisibility, before any later regularity tolerance is requested. -/
theorem exists_divisible_colour_approximation_parameters
    (k c M₀ D s : ℕ) (I : Type u) [Fintype I] [LinearOrder I]
    (hk : 1 ≤ k) (hc : 0 < c) (hD : 0 < D)
    {ν ρ : ℝ} (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧
      ∀ γ : ℝ, 0 < γ → ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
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
  obtain ⟨δ, hδ, N, hN, h⟩ := exists_equitable_regular_colour_approximation_bound.{u, v}
    k c M s I hk hc hM hρ hγ
  refine ⟨δ, hδ, N, hN, ?_⟩
  intro n hn V instV hsize e Ω hlarge f hreg
  obtain ⟨g, decode, hsize', hregular, hnonempty, hedit⟩ :=
    h n hn V hsize e Ω hlarge f hreg
  exact ⟨g, decode, hsize', hregular, hnonempty,
    hedit.trans (mul_le_mul_of_nonneg_right hratio (Nat.cast_nonneg _))⟩

end SingletonTransfer.Regularity.RandomSplit
