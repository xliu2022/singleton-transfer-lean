module

public import SingletonTransfer.Regularity.PrescribedColourRebalance
public import SingletonTransfer.Regularity.PrescribedDensityTargets
public import SingletonTransfer.Regularity.EquitableFaceSplit

/-!
# Rebalancing actual colours toward arbitrary prescribed densities

The same colour names are retained. Integer transport controls the actual
edit cost, while random splitting controls all tests. Rounding a probability
vector costs at most one count per colour and half the colour count in the
edit budget. Zero prescribed probabilities remain exactly absent.

For actual face tests, the source tolerance depends only on the colour count
and requested output error. The test count, fine-volume floor, permitted
rounding cost and all actual data are chosen afterwards.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open scoped BigOperators
open FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} [DecidableEq X]

omit [DecidableEq X] in
/-- Moving an integer target to its prescribed real density costs at most
one count on any test, including tests in an empty ambient set. -/
theorem rounded_target_density_error (Ω B : Finset X) (hBΩ : B ⊆ Ω)
    (n : ℕ) (p : ℝ) (hround : |(n : ℝ) - p * Ω.card| ≤ 1) :
    |((n : ℝ) / Ω.card - p) * B.card| ≤ 1 := by
  by_cases hΩ : Ω.card = 0
  · have hΩempty : Ω = ∅ := Finset.card_eq_zero.mp hΩ
    have hBempty : B = ∅ := Finset.subset_empty.mp (by simpa only [hΩempty] using hBΩ)
    simp only [hBempty, Finset.card_empty, Nat.cast_zero, mul_zero, abs_zero, zero_le_one]
  · have hN : (Ω.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hΩ
    calc
      _ = |(n : ℝ) / Ω.card - p| * B.card := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg B.card : (0 : ℝ) ≤ B.card)]
      _ ≤ |(n : ℝ) / Ω.card - p| * Ω.card :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast Finset.card_le_card hBΩ) (abs_nonneg _)
      _ = |((n : ℝ) / Ω.card - p) * Ω.card| := by
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg Ω.card : (0 : ℝ) ≤ Ω.card)]
      _ = |(n : ℝ) - p * Ω.card| := by rw [sub_mul, div_mul_cancel₀ _ hN]
      _ ≤ 1 := hround

/-- One actual recolouring realizes the prescribed probabilities up to
integer rounding, preserves zero targets, and separates the L1 edit cost
from the random test-count error. No ambient nonemptiness is required. -/
theorem exists_density_colour_rebalance_counts {c : ℕ}
    (Ω : Finset X) (f : Ω → Fin c) (p : Fin c → ℝ)
    (hp : Palette.IsProbabilityWeight p)
    {test : Finset X → Prop} (T : Finset (Finset X))
    (hcover : ∀ B, test B → B ⊆ Ω → B ∈ T)
    {θ δ : ℝ} (hθ : 0 ≤ θ) (hδ : 0 ≤ δ)
    (hreg : ∀ i, RegularOn (cell Ω f i) Ω test (relativeDensity (cell Ω f i) Ω) δ)
    (hfailure : ∀ i, (labelCell f i).Nonempty →
      2 * (c : ℝ) * (T.card + 1) *
        Real.exp (-2 * (θ * Ω.card) ^ 2 / (labelCell f i).card) < 1) :
    ∃ g : Ω → Fin c,
      (∀ j, |((cell Ω g j).card : ℝ) - p j * Ω.card| ≤ 1) ∧
      (∀ j, p j = 0 → cell Ω g j = ∅) ∧
      ((changedLabels f g).card : ℝ) ≤
        ((Ω.card : ℝ) / 2) * ∑ j, |relativeDensity (cell Ω f j) Ω - p j| + c / 2 ∧
      (∀ j B, test B → B ⊆ Ω →
        |discrepancy (cell Ω g j) B (p j)| ≤
          ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * Ω.card + 1) := by
  obtain ⟨n, hn, herr, hzero⟩ := exists_prescribed_density_targets_strict p hp Ω.card
  obtain ⟨g, hsize, hedit, hdisc⟩ := exists_prescribed_colour_rebalance_discrepancy
    Ω f n hn T hcover hθ hδ hreg hfailure
  have hm : ∑ i, (cell Ω f i).card = Ω.card := by
    simpa only [card_cell_labelCell, Fintype.card_coe] using sum_labelCell_card f
  have hdensity (i : Fin c) : relativeDensity (cell Ω f i) Ω =
      ((cell Ω f i).card : ℝ) / Ω.card := by
    rw [relativeDensity, Finset.inter_eq_left.mpr (cell_subset Ω f i)]
  refine ⟨g, ?_, ?_, ?_, ?_⟩
  · intro j
    rw [hsize j]
    exact (herr j).le
  · intro j hj
    apply Finset.card_eq_zero.mp
    rw [hsize j]
    exact hzero j (by rw [hj, zero_mul])
  · have hcost := sum_nat_sub_le_prescribed_density (fun i => (cell Ω f i).card) n p hm hn
      (fun i => (herr i).le)
    have h := (Nat.cast_le.mpr hedit).trans hcost
    simpa only [← hdensity, Fintype.card_fin] using h
  · intro j B hB hBΩ
    have hid : discrepancy (cell Ω g j) B (p j) =
        discrepancy (cell Ω g j) B ((n j : ℝ) / Ω.card) +
          ((n j : ℝ) / Ω.card - p j) * B.card := by
      simp only [discrepancy]
      ring
    rw [hid]
    exact (abs_add_le _ _).trans
      (add_le_add (hdisc j B hB hBΩ)
        (rounded_target_density_error Ω B hBΩ (n j) (p j) (herr j).le))

/-- For each requested output error, the source tolerance is fixed before
the face-test count, volume floor, rounding allowance and actual vertex data.
The edit cost is half the actual density L1 distance plus the independent
rounding allowance; it does not include the random regularity error. -/
theorem exists_density_rebalance_source_tolerance
    (c : ℕ) (hc : 0 < c) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ (k s : ℕ) (I : Type u) [Fintype I] [LinearOrder I], 1 ≤ k →
        ∀ ρ ζ : ℝ, 0 < ρ → 0 < ζ →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) ≤ n) →
              ∀ (e : Face k I) (Ω : Finset (LocalVertices V e.val)),
                ρ * (n : ℝ) ^ k ≤ Ω.card →
                ∀ (f : Ω → Fin c) (p : Fin c → ℝ), Palette.IsProbabilityWeight p →
                  (∀ i, RegularOn (cell Ω f i) Ω (FaceTest s e)
                    (relativeDensity (cell Ω f i) Ω) δ) →
                  ∃ g : Ω → Fin c,
                    (∀ j, |((cell Ω g j).card : ℝ) - p j * Ω.card| ≤ 1) ∧
                    (∀ j, p j = 0 → cell Ω g j = ∅) ∧
                    (∀ j, RegularOn (cell Ω g j) Ω (FaceTest s e) (p j) γ) ∧
                    ((changedLabels f g).card : ℝ) ≤
                      ((1 / 2 : ℝ) * ∑ j, |relativeDensity (cell Ω f j) Ω - p j| + ζ) *
                        Ω.card := by
  let A : ℝ := ((c : ℝ) + 1) ^ 2
  have hA : 0 < A := sq_pos_of_pos (by positivity)
  let δ : ℝ := γ ^ 2 / (2 * A)
  have hδ : 0 < δ := div_pos (sq_pos_of_pos hγ) (by positivity)
  have hid : δ * (2 * A) = γ ^ 2 := div_mul_cancel₀ _ (by positivity : 2 * A ≠ 0)
  refine ⟨δ, hδ, ?_⟩
  intro k s I instI instOrder hk ρ ζ hρ hζ
  let θ : ℝ := min δ (2 * ζ)
  have hθ : 0 < θ := lt_min hδ (by positivity)
  have hθδ : θ ≤ δ := min_le_left _ _
  have hθζ : θ ≤ 2 * ζ := min_le_right _ _
  have hbudget : (c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ + θ ≤ γ ^ 2 := by
    have hmono := mul_le_mul_of_nonneg_left hθδ
      (by positivity : (0 : ℝ) ≤ (c : ℝ) * ((c : ℝ) + 1) + 1)
    have heq : (c : ℝ) * ((c : ℝ) + 1) * δ + (c : ℝ) * δ + δ = A * δ := by
      dsimp only [A]
      ring
    nlinarith only [hmono, heq, hid, sq_nonneg γ]
  obtain ⟨N, hN⟩ := exists_uniform_face_split_budget.{u, v} k c s I hk hc hθ hρ
  refine ⟨max 1 N, lt_of_lt_of_le Nat.zero_lt_one (Nat.le_max_left _ _), ?_⟩
  intro n hn V instV hsize e Ω hlarge f p hp hreg
  have hnN : N ≤ n := (Nat.le_max_right _ _).trans hn
  obtain ⟨hΩ, hround, _⟩ := hN n hnN V hsize e Ω Ω (Finset.Subset.refl _) hlarge
  have hone : (1 : ℝ) ≤ θ * Ω.card := (by exact_mod_cast hc : (1 : ℝ) ≤ c).trans hround
  have hfailure (i : Fin c) (hi : (labelCell f i).Nonempty) :
      2 * (c : ℝ) * ((faceTestFamily (V := V) s e).card + 1) *
        Real.exp (-2 * (θ * Ω.card) ^ 2 / (labelCell f i).card) < 1 := by
    have hi' : (cell Ω f i).Nonempty := by
      apply Finset.card_pos.mp
      rw [card_cell_labelCell]
      exact hi.card_pos
    have ht := (hN n hnN V hsize e (cell Ω f i) Ω (cell_subset Ω f i) hlarge).2.2 hi'
    simpa only [card_cell_labelCell] using ht
  obtain ⟨g, hsizeg, hzero, hedit, hdisc⟩ := exists_density_colour_rebalance_counts
    Ω f p hp (faceTestFamily (V := V) s e)
    (fun B hB _ => (mem_faceTestFamily s e B).mpr hB) hθ.le hδ.le hreg hfailure
  refine ⟨g, hsizeg, hzero, ?_, ?_⟩
  · intro j
    apply DiscrepancyOn.regularOn (δ := γ) ?_ hΩ hγ
    intro B hB hBΩ
    have hd := hdisc j B hB hBΩ
    have hb := mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg Ω.card)
    nlinarith
  · have hr := mul_le_mul_of_nonneg_right hθζ (Nat.cast_nonneg Ω.card)
    nlinarith [hedit]

end SingletonTransfer.Regularity.RandomSplit
