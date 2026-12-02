module

public import SingletonTransfer.Density.VertexPairDeficit
public import SingletonTransfer.Density.FaceSamplingBounds

/-!
# Simultaneous vertex–pair density of an actual face coloring

There are only `2^n` vertex sets. For each set the full pair-test deficit
has exponentially small upper tail at scale `n^3`, while its expectation
is small by the conditional link estimate. A finite union bound therefore
produces one coloring satisfying every vertex–pair test at once.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel TestSystem

universe u
variable {n : ℕ} {C : Type u} [Fintype C] [DecidableEq C]

theorem splitDefect_upper_tail (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n) (s : Fin 3)
    (A : Finset (Fin n)) (d : ℝ) {ζ : ℝ} (hζ : 0 ≤ ζ) :
    let f := fun χ : Face 2 (Fin n) → C => (P.graphOfFaceColours χ).splitDefect s A d
    (∑ χ, if ζ * (n : ℝ) ^ 3 / 2 ≤
        f χ - mean (piWeight (fun _ : Face 2 (Fin n) => w)) f
      then ∏ q, w (χ q) else 0) ≤
        Real.exp (-(ζ ^ 2 / 72) * (n : ℝ) ^ 2) := by
  intro f
  let B : ℝ := ((6 : ℝ) * n) ^ 2 * (n : ℝ) ^ 2
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hB : 0 < B := by dsimp [B]; positivity
  have hsum : (∑ _q : Face 2 (Fin n), ((6 : ℝ) * n) ^ 2) ≤ B := by
    have h := FaceSamplingBounds.influence_sum_sq_le 3 n
    norm_num only [Nat.factorial, Nat.reduceSub] at h
    exact h
  have hbudget : B⁻¹ * (∑ _q : Face 2 (Fin n), ((6 : ℝ) * n) ^ 2) ≤ 1 := by
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hB.le)).trans_eq
      (inv_mul_cancel₀ hB.ne')
  have htail := Probability.bounded_differences_upper_tail_weighted w hw f
    (fun _ => (6 : ℝ) * n)
    (fun q χ c => faceColours_splitDefect_bounded_difference P χ q c s A d)
    (ζ * (n : ℝ) ^ 3 / 2) B⁻¹ (by positivity) hbudget
  have hexp : -2 * (ζ * (n : ℝ) ^ 3 / 2) ^ 2 * B⁻¹ =
      -(ζ ^ 2 / 72) * (n : ℝ) ^ 2 := by
    have h := FaceSamplingBounds.tail_exponent_eq (k := 3) (ε := ζ)
      (a := 6) (by decide) (by norm_num) hnR
    norm_num only [Nat.reduceSub, pow_two] at h
    simpa only [B, div_eq_mul_inv, pow_two] using h
  rw [hexp] at htail
  simpa only [mean, piWeight, mul_comm] using htail

theorem exists_faceColour_vertexPairDense (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) (hn : 0 < n) {d η : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hd : P.CoordinateDegreeAtLeast w d) (hη : 0 < η)
    (hcollision : (3 : ℝ) / n ≤ η / 4)
    (hlink : Real.exp (-(η / 8) ^ 2 * n) ≤ η / 8)
    (hfailure : (2 : ℝ) ^ (3 * n) *
      Real.exp (-((η / 2) ^ 2 / 72) * (n : ℝ) ^ 2) < 1) :
    ∃ χ : Face 2 (Fin n) → C,
      (P.graphOfFaceColours χ).TestDense VertexPairDensity.tests d η := by
  let μ := piWeight (fun _ : Face 2 (Fin n) => w)
  let bad (A : Finset (Fin n)) : Set (Face 2 (Fin n) → C) :=
    {χ | (η / 2) * (n : ℝ) ^ 3 / 2 ≤
      (P.graphOfFaceColours χ).splitDefect 0 A d -
        mean μ (fun ψ => (P.graphOfFaceColours ψ).splitDefect 0 A d)}
  have hbad (A : Finset (Fin n)) :
      (∑ χ, if χ ∈ bad A then ∏ q, w (χ q) else 0) ≤
        Real.exp (-((η / 2) ^ 2 / 72) * (n : ℝ) ^ 2) :=
    splitDefect_upper_tail P hw hn 0 A d (by positivity)
  have htotal : (Fintype.card (Finset (Fin n)) : ℝ) *
      Real.exp (-((η / 2) ^ 2 / 72) * (n : ℝ) ^ 2) < 1 := by
    have hpow : (2 : ℝ) ^ n ≤ 2 ^ (3 * n) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hc : (Fintype.card (Finset (Fin n)) : ℝ) = (2 : ℝ) ^ n := by simp
    rw [hc]
    exact (mul_le_mul_of_nonneg_right hpow (Real.exp_nonneg _)).trans_lt hfailure
  obtain ⟨χ, hχ⟩ := Probability.exists_forall_of_weighted_tail_lt_one w hw bad hbad htotal
  refine ⟨χ, (KGraph.testDense_splitCoordinate_iff_defect _ 0 d η).mpr ?_⟩
  intro A
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hC : (3 : ℝ) ≤ (η / 4) * n := (div_le_iff₀ hnR).mp hcollision
  have hE := mul_le_mul_of_nonneg_left hlink hnR.le
  have hinner : 3 + (η / 8) * n + n * Real.exp (-(η / 8) ^ 2 * n) ≤ (η / 2) * n := by
    nlinarith only [hC, hE]
  have hmean := (mean_splitDefect_le P hw hn hd0 hd1 hd 0 A
    (by positivity : 0 ≤ η / 8)).trans
      (mul_le_mul_of_nonneg_left hinner (sq_nonneg (n : ℝ)))
  have hgood := hχ A
  change ¬ ((η / 2) * (n : ℝ) ^ 3 / 2 ≤
    (P.graphOfFaceColours χ).splitDefect 0 A d -
      mean μ (fun ψ => (P.graphOfFaceColours ψ).splitDefect 0 A d)) at hgood
  have hpositive : 0 ≤ η * (n : ℝ) ^ 3 := by positivity
  change (P.graphOfFaceColours χ).splitDefect 0 A d ≤ η * (Fintype.card (Fin n) : ℝ) ^ 3
  rw [Fintype.card_fin]
  nlinarith only [hmean, lt_of_not_ge hgood, hpositive]

end SingletonTransfer.Palette

namespace SingletonTransfer.VertexPairSamplingBounds

theorem eventually_small_link_tail {ε : ℝ} (hε : 0 < ε) :
    ∃ M : ℕ, ∀ n : ℕ, M ≤ n → Real.exp (-ε ^ 2 * n) ≤ ε := by
  have hsq : 0 < ε ^ 2 := sq_pos_of_pos hε
  obtain ⟨M, hM⟩ := exists_nat_gt (max 0 (-Real.log ε / ε ^ 2))
  refine ⟨M, ?_⟩
  intro n hn
  have hmn : (M : ℝ) ≤ n := by exact_mod_cast hn
  have hn' : -Real.log ε / ε ^ 2 ≤ n :=
    ((le_max_right _ _).trans hM.le).trans hmn
  have hlog := (div_le_iff₀ hsq).mp hn'
  calc
    _ ≤ Real.exp (Real.log ε) := Real.exp_le_exp.mpr (by nlinarith only [hlog])
    _ = ε := Real.exp_log hε

end SingletonTransfer.VertexPairSamplingBounds

namespace SingletonTransfer.Palette

universe u
variable {C : Type u} [Fintype C] [DecidableEq C]

/-- Every supported palette degree lower bound is realized by actual
arbitrarily large hypergraphs satisfying every vertex–pair test. -/
theorem exists_large_faceColour_vertexPairDense (P : Palette 3 C) {w : C → ℝ}
    (hw : IsProbabilityWeight w) {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hd : P.CoordinateDegreeAtLeast w d) {η : ℝ} (hη : 0 < η) (N : ℕ) :
    ∃ n : ℕ, N ≤ n ∧ ∃ χ : Face 2 (Fin n) → C,
      (P.graphOfFaceColours χ).TestDense VertexPairDensity.tests d η := by
  obtain ⟨M, hM⟩ := VertexPairSamplingBounds.eventually_small_link_tail
    (by positivity : 0 < η / 8)
  obtain ⟨n, hn, hcollision, hfailure⟩ := FaceSamplingBounds.exists_large_size
    (k := 3) (ε := η / 2) (a := 6) (by decide) (by positivity) (by norm_num) (max N M)
  have hn0 : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_right _ _).trans hn)
  have hnNM : max N M ≤ n := (le_max_left _ _).trans hn
  have hcoll : (3 : ℝ) / n ≤ η / 4 := by
    norm_num only [Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
      Nat.cast_ofNat] at hcollision
    linarith only [hcollision]
  have hfail : (2 : ℝ) ^ (3 * n) *
      Real.exp (-((η / 2) ^ 2 / 72) * (n : ℝ) ^ 2) < 1 := by
    norm_num only [Nat.choose, Nat.reduceSub, Nat.reduceMul, Nat.reduceAdd, Nat.reduceDiv,
      Nat.cast_ofNat, pow_one] at hfailure
    exact hfailure
  obtain ⟨χ, hχ⟩ := exists_faceColour_vertexPairDense P hw hn0 hd0 hd1 hd hη hcoll
    (hM n ((le_max_right _ _).trans hnNM)) hfail
  exact ⟨n, (le_max_left _ _).trans hnNM, χ, hχ⟩

end SingletonTransfer.Palette
