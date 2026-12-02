module

public import SingletonTransfer.Density.FaceInfluence
public import SingletonTransfer.Density.FaceSamplingBounds
public import SingletonTransfer.Density.Uniform
public import SingletonTransfer.Probability.WeightedMeasure
public import SingletonTransfer.Probability.BoundedDifferences

/-!
# Simultaneous density of the random face-colouring construction

The influence bound gives an exponential tail for each actual coordinate-test
count. There are only `2^(choose(k,k-2)*n^(k-2))` test collections. A finite
union bound therefore produces one colouring satisfying every test at once.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open MeasureTheory
open scoped BigOperators

universe u
variable {k n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

section Measures

variable [MeasurableSpace C] [MeasurableSingletonClass C]

/-- A fixed test count has the face-colouring exponential lower-tail bound. -/
theorem faceColour_edgeCount_lower_tail (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hk : 0 < k) (hn : 0 < n)
    (S : TestSystem k) (Q : TestSystem.Relations S (Fin n)) {ε : ℝ} (hε : 0 ≤ ε) :
    (Probability.productWeight (Face (k - 1) (Fin n)) w hw).real
      {χ | (TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) -
        (∑ ψ : Face (k - 1) (Fin n) → C,
          (TestSystem.edgeCount (P.graphOfFaceColours ψ) S Q : ℝ) * ∏ s, w (ψ s)) ≤
          -(ε * (n : ℝ) ^ k / 2)} ≤
      Real.exp (-(ε ^ 2 / (2 * (k.factorial : ℝ) ^ 2)) * (n : ℝ) ^ (k - 1)) := by
  classical
  let : Nonempty C := nonempty_of_isProbabilityMeasure (Probability.ofWeight w hw)
  let f : (Face (k - 1) (Fin n) → C) → ℝ :=
    fun χ => TestSystem.edgeCount (P.graphOfFaceColours χ) S Q
  let B : ℝ := ((k.factorial : ℝ) * n) ^ 2 * (n : ℝ) ^ (k - 1)
  have ha : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB : 0 < B := by dsimp [B]; positivity
  have ht : B⁻¹ * (∑ _s : Face (k - 1) (Fin n), ((k.factorial : ℝ) * n) ^ 2) ≤ 1 := by
    calc
      _ ≤ B⁻¹ * B := mul_le_mul_of_nonneg_left
        (FaceSamplingBounds.influence_sum_sq_le k n) (inv_nonneg.mpr hB.le)
      _ = 1 := inv_mul_cancel₀ hB.ne'
  have hchange (s : Face (k - 1) (Fin n)) (χ : Face (k - 1) (Fin n) → C) (c : C) :
      |f χ - f (Function.update χ s c)| ≤ (k.factorial : ℝ) * n := by
    simpa only [Fintype.card_fin] using
      faceColours_edgeCount_bounded_difference P hk S Q χ s c
  have htail := Probability.bounded_differences_lower_tail_pi
    (Probability.ofWeight w hw) f (fun _ => (k.factorial : ℝ) * n)
    (measurable_of_finite f) hchange (ε * (n : ℝ) ^ k / 2) B⁻¹
    (by positivity) ht
  change (Probability.productWeight (Face (k - 1) (Fin n)) w hw).real
    {χ | f χ - ∫ ψ, f ψ ∂Probability.productWeight (Face (k - 1) (Fin n)) w hw ≤
      -(ε * (n : ℝ) ^ k / 2)} ≤ _ at htail
  rw [Probability.integral_productWeight] at htail
  have hexp : -2 * (ε * (n : ℝ) ^ k / 2) ^ 2 * B⁻¹ =
      -(ε ^ 2 / (2 * (k.factorial : ℝ) ^ 2)) * (n : ℝ) ^ (k - 1) := by
    simpa only [B, div_eq_mul_inv] using
      FaceSamplingBounds.tail_exponent_eq (by omega : 1 ≤ k) ha hnR (ε := ε)
  rw [hexp] at htail
  exact htail

end Measures

/-- Once the explicit collision and union bounds hold, one colouring is
dense in every complete-layer coordinate test. -/
theorem exists_faceColour_testDense (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hk : 0 < k) (hn : 0 < n)
    {ε : ℝ} (hε : 0 < ε)
    (hcollision : (k.choose 2 : ℝ) / n ≤ ε / 2)
    (hfailure : (2 : ℝ) ^ (k.choose (k - 2) * n ^ (k - 2)) *
      Real.exp (-(ε ^ 2 / (2 * (k.factorial : ℝ) ^ 2)) * (n : ℝ) ^ (k - 1)) < 1) :
    ∃ χ : Face (k - 1) (Fin n) → C,
      (P.graphOfFaceColours χ).TestDense (TestSystem.completeLayer k) (weightedValue P w) ε := by
  classical
  let : MeasurableSpace C := ⊤
  let S := TestSystem.completeLayer k
  let μ := Probability.productWeight (Face (k - 1) (Fin n)) w hw
  let bad (Q : TestSystem.Relations S (Fin n)) : Set (Face (k - 1) (Fin n) → C) :=
    {χ | (TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) -
      (∑ ψ : Face (k - 1) (Fin n) → C,
        (TestSystem.edgeCount (P.graphOfFaceColours ψ) S Q : ℝ) * ∏ s, w (ψ s)) ≤
      -(ε * (n : ℝ) ^ k / 2)}
  have hbad (Q : TestSystem.Relations S (Fin n)) : μ.real (bad Q) ≤
      Real.exp (-(ε ^ 2 / (2 * (k.factorial : ℝ) ^ 2)) * (n : ℝ) ^ (k - 1)) :=
    faceColour_edgeCount_lower_tail P hw hk hn S Q hε.le
  have htotal : (Fintype.card (TestSystem.Relations S (Fin n)) : ℝ) *
      Real.exp (-(ε ^ 2 / (2 * (k.factorial : ℝ) ^ 2)) * (n : ℝ) ^ (k - 1)) < 1 := by
    simpa only [S, TestSystem.card_relations_completeLayer, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat] using hfailure
  obtain ⟨χ, hχ⟩ := Probability.exists_forall_of_card_mul_tail_lt_one bad hbad htotal
  refine ⟨χ, ?_⟩
  intro Q
  have hgood := hχ Q
  change ¬((TestSystem.edgeCount (P.graphOfFaceColours χ) S Q : ℝ) -
    (∑ ψ : Face (k - 1) (Fin n) → C,
      (TestSystem.edgeCount (P.graphOfFaceColours ψ) S Q : ℝ) * ∏ s, w (ψ s)) ≤
    -(ε * (n : ℝ) ^ k / 2)) at hgood
  have hmean := mean_faceColour_edgeCount_lower P hw hn S Q
  have herror := mul_le_mul_of_nonneg_right hcollision
    (pow_nonneg (Nat.cast_nonneg n : (0 : ℝ) ≤ n) k)
  simp only [Fintype.card_fin]
  have hstrict := lt_of_not_ge hgood
  linarith

/-- At every positive tolerance and every minimum order, an actual generated
graph satisfies all complete-layer density tests. -/
theorem exists_large_faceColour_testDense (P : Palette k C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hk : 2 ≤ k) {ε : ℝ} (hε : 0 < ε) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ χ : Face (k - 1) (Fin n) → C,
      (P.graphOfFaceColours χ).TestDense (TestSystem.completeLayer k) (weightedValue P w) ε := by
  obtain ⟨n, hn, hcollision, hfailure⟩ := FaceSamplingBounds.exists_large_size hk hε
    (Nat.cast_pos.mpr (Nat.factorial_pos k) : (0 : ℝ) < k.factorial) N
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  obtain ⟨χ, hχ⟩ := exists_faceColour_testDense P hw (by omega) hnpos hε hcollision hfailure
  exact ⟨n, (le_max_left _ _).trans hn, χ, hχ⟩

end SingletonTransfer.Palette
