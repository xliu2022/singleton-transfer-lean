module

public import SingletonTransfer.Constructions.EffectiveCSPTestability
public import SingletonTransfer.Constructions.MixedCSPPaddingBounds
public import SingletonTransfer.Constructions.WeightedMixedCSPTestability

/-! Executable rational cutoffs for mixed-arity testing, also for arbitrary
real probability weights. Padding and real-weight closure add no oracle. -/

@[expose] public section

namespace SingletonTransfer.FiniteCSP

open scoped BigOperators

/-- Padding uses one rational error and a direct integer collision cutoff. -/
def effectiveMixedCSPTestabilityBound (h q : ℕ) {ε : ℚ} (hε : 0 < ε) : ℕ :=
  let δ : ℚ := ε / (4 * ((h : ℚ) + 1))
  max (effectiveCSPTestabilityBound h q (ε := δ) (div_pos hε (by positivity)))
    (⌊(h : ℚ)^2 / δ⌋₊ + 1)

universe u

theorem effectiveMixedCSPTestabilityBound_spec (h q : ℕ) (hh : 0 < h) (hq : 0 < q)
    {ε : ℚ} (hε : 0 < ε) :
    0 < effectiveMixedCSPTestabilityBound h q hε ∧
      ∀ (V : Type u) [Fintype V] (C : MixedSystem h V (Fin q)),
        C.LocallySatisfiable (effectiveMixedCSPTestabilityBound h q hε) →
          ∃ σ : V → Fin q, C.violationDensity σ ≤ (ε : ℝ) := by
  classical
  let δ : ℚ := ε / (4 * ((h : ℚ) + 1))
  have hδQ : 0 < δ := div_pos hε (by positivity)
  have hδ : (0 : ℝ) < δ := Rat.cast_pos.mpr hδQ
  let M₀ := effectiveCSPTestabilityBound h q hδQ
  obtain ⟨hM₀, hMtest⟩ := effectiveCSPTestabilityBound_spec h q hh hq hδQ
  let N := ⌊(h : ℚ)^2 / δ⌋₊ + 1
  let M := effectiveMixedCSPTestabilityBound h q hε
  have hM : 0 < M := hM₀.trans_le (le_max_left _ _)
  refine ⟨hM, ?_⟩
  intro V _ C hC
  by_cases hn : Fintype.card V ≤ M
  · obtain ⟨σ, hσ⟩ := hC.satisfies hn
    refine ⟨σ, ?_⟩
    have hz : C.violationDensity σ = 0 := by
      unfold MixedSystem.violationDensity
      apply Finset.sum_eq_zero
      intro r _
      rw [(hσ r).violationCount_eq_zero, Nat.cast_zero, zero_div]
    rw [hz]
    exact (Rat.cast_pos.mpr hε).le
  · have hnNat : 0 < Fintype.card V := hM.trans (lt_of_not_ge hn)
    let : Nonempty V := Fintype.card_pos_iff.mp hnNat
    have hnR : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hnNat
    have hlocal : C.padded.LocallySatisfiable M₀ := hC.padded.mono (le_max_left _ _)
    obtain ⟨σ, hσ⟩ := hMtest V C.padded hlocal
    have hpadded : (C.padded.violationCount σ : ℝ) / (Fintype.card V : ℝ)^h ≤ (δ : ℝ) :=
      (div_le_iff₀ (pow_pos hnR _)).mpr hσ
    have hNV : (N : ℝ) < Fintype.card V := by
      exact_mod_cast ((le_max_right M₀ N).trans_lt (lt_of_not_ge hn))
    have hNQ : (h : ℚ)^2 / δ < N := by
      simpa only [N, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one ((h : ℚ)^2 / δ)
    have hN : (h : ℝ)^2 / (δ : ℝ) < N := by exact_mod_cast hNQ
    have hcollision : (h : ℝ)^2 / Fintype.card V < (δ : ℝ) := by
      apply (div_lt_iff₀ hnR).mpr
      have hs := (div_lt_iff₀ hδ).mp (hN.trans hNV)
      simpa only [mul_comm] using hs
    have hformulaQ : δ * (4 * ((h : ℚ) + 1)) = ε := div_mul_cancel₀ ε (by positivity)
    have hformula : (δ : ℝ) * (4 * ((h : ℝ) + 1)) = (ε : ℝ) := by exact_mod_cast hformulaQ
    refine ⟨σ, (C.violationDensity_le_padded σ).trans ?_⟩
    calc
      _ ≤ ((h : ℝ) + 1) * ((δ : ℝ) + δ) := mul_le_mul_of_nonneg_left
        (add_le_add hpadded hcollision.le) (by positivity)
      _ ≤ (ε : ℝ) := by nlinarith only [hformula, show (0 : ℝ) ≤ (ε : ℝ) from Rat.cast_nonneg.mpr hε.le]

open Filter Regularity Regularity.UnaryPartition Reduced.Sampling
open scoped Topology

/-- Exactly the same executable cutoff works for arbitrary real weights.
Only the finite repair witnesses pass to a limit. -/
theorem effectiveMixedCSPTestabilityBound_weighted_spec
    (h q : ℕ) (hh : 0 < h) (hq : 0 < q) {ε : ℚ} (hε : 0 < ε) :
    0 < effectiveMixedCSPTestabilityBound h q hε ∧
      ∀ m : ℕ, ∀ μ : Fin m → ℝ, Palette.IsProbabilityWeight μ →
        ∀ C : MixedSystem h (Fin m) (Fin q),
          C.LocallySatisfiable (effectiveMixedCSPTestabilityBound h q hε) →
            ∃ σ : Fin m → Fin q, C.weightedViolations μ σ ≤ (ε : ℝ) := by
  classical
  obtain ⟨hM, htest⟩ := effectiveMixedCSPTestabilityBound_spec h q hh hq hε
  refine ⟨hM, ?_⟩
  intro m μ hμ C hC
  obtain ⟨n, labels, hn, hlim⟩ := exists_unary_weight_approximation μ hμ 1
  let P : ∀ j : ℕ, UnaryPartition (Fin (n j)) := fun j => ⟨m, labels j⟩
  have hwlim : Tendsto (fun j => (P j).labelMass) atTop (𝓝 μ) :=
    tendsto_pi_nhds.mpr hlim
  have hassign : ∀ j, ∃ σ : Fin m → Fin q,
      C.weightedViolations (P j).labelMass σ ≤ (ε : ℝ) := by
    intro j
    let : Nonempty (Fin (n j)) := ⟨⟨0, (hn j).2⟩⟩
    obtain ⟨τ, hτ⟩ := htest (Fin (n j)) (C.clone (P j).label) (hC.clone (P j).label)
    apply exists_mixed_labelling_of_clone (P j) C τ
    simpa only [MixedSystem.weightedViolations_uniform] using hτ
  exact (MixedSystem.isClosed_exists_weightedViolations_le C (ε : ℝ)).mem_of_tendsto hwlim
    (Filter.Eventually.of_forall hassign)

end SingletonTransfer.FiniteCSP
