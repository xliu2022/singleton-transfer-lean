module

public import SingletonTransfer.Hypergraph.AveragedCodegreeSampling
public import SingletonTransfer.Hypergraph.MixtureCliqueSampling
public import SingletonTransfer.Palette.CoordinateDeletion

/-! # Exact clique marginals from actual averaged minimum codegree -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

variable {k T : ℕ} {A : Type u} {Ω : Type v}
  [Fintype A] [DecidableEq A] [Nonempty A] [Fintype Ω]

theorem mean_fixedFailure_le_of_averageCodegree (G : Ω → KGraph k A) (hk : 2 ≤ k)
    {ν : Ω → ℝ} (hν : Palette.IsProbabilityWeight ν) {r : ℝ} (hr : 0 ≤ r)
    (hG : HasAverageMinCodegree G ν ((1 - r) * Fintype.card A))
    (e : Fin k ↪ Fin T) (i : Fin T) (a : A) :
    mean ν (fun ω => Palette.fixedFailure (G ω).toPalette (uniformWeight A) e i a) ≤
      r + ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ) := by
  have hμ : Palette.IsProbabilityWeight (uniformWeight A) := isProbabilityWeight_uniformWeight
  have hd (s : Fin k) (x : A) :=
    mean_fixedSuccess_tuples_lower_of_averageCodegree G hk hν hr hG s x
  simp_rw [Palette.fixedSuccess_tuples_eq_conditionalDegree] at hd
  by_cases hi : i ∈ Set.range e
  · obtain ⟨s, rfl⟩ := hi
    simp_rw [Palette.fixedFailure_hit _ hμ]
    rw [mean_sub, mean_const hν]
    linarith only [hd s a]
  · simp_rw [Palette.fixedFailure_miss _ hμ e i hi]
    rw [mean_sub, mean_const hν]
    let s : Fin k := ⟨0, by omega⟩
    have hmean := mean_mono hμ.1 (hd s)
    rw [mean_const hμ, mean_swap] at hmean
    simp_rw [Palette.mean_conditionalDegree] at hmean
    linarith only [hmean]

theorem fixedSuccess_mixtureCliqueTuples_lower_of_averageCodegree
    (G : Ω → KGraph k A) (hk : 2 ≤ k)
    {ν : Ω → ℝ} (hν : Palette.IsProbabilityWeight ν) {r : ℝ} (hr : 0 ≤ r)
    (hG : HasAverageMinCodegree G ν ((1 - r) * Fintype.card A))
    (i : Fin T) (a : A) :
    1 - (T.choose k : ℝ) * (r + ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ)) ≤
      fixedSuccess (uniformWeight A) (mixtureCliqueTuples G T) i a :=
  fixedSuccess_mixtureCliqueTuples_lower G isProbabilityWeight_uniformWeight hν i a
    (fun e => mean_fixedFailure_le_of_averageCodegree G hk hν hr hG (faceEnumeration e) i a)

/-- A single shared random graph provides the consistent witness for every
supported clique. The marginal law is exactly uniform, not approximate. -/
theorem exists_exact_clique_marginals_of_averageCodegree
    (G : Ω → KGraph k A) (hk : 2 ≤ k) (hkT : k ≤ T)
    {ν : Ω → ℝ} (hν : Palette.IsProbabilityWeight ν) {r : ℝ} (hr : 0 ≤ r)
    (hG : HasAverageMinCodegree G ν ((1 - r) * Fintype.card A))
    (hsmall : (T : ℝ) * (T.choose k : ℝ) *
      (r + ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ)) < 1) :
    ∃ ζ : (Fin T → A) → ℝ, Palette.IsProbabilityWeight ζ ∧
      (∀ t, ζ t ≠ 0 → Function.Injective t ∧
        ∃ ω, Palette.IsCompleteTuple (G ω).toPalette t) ∧
      ∀ i a, (∑ t, if t i = a then ζ t else 0) = uniformWeight A a := by
  classical
  have hT : 0 < T := by omega
  have hTR : (0 : ℝ) < T := Nat.cast_pos.mpr hT
  let i : Fin T := ⟨0, hT⟩
  have hgood (a : A) : 1 - 1 / (T : ℝ) <
      fixedSuccess (uniformWeight A) (mixtureCliqueTuples G T) i a := by
    have hb := fixedSuccess_mixtureCliqueTuples_lower_of_averageCodegree G hk hν hr hG i a
    have herr : (T.choose k : ℝ) *
        (r + ((k - 1).choose 2 : ℝ) / (Fintype.card A : ℝ)) < 1 / (T : ℝ) := by
      apply (lt_div_iff₀ hTR).mpr
      nlinarith only [hsmall]
    linarith only [herr, hb]
  obtain ⟨ζ, hζ, hsupp, hmarg⟩ := exists_exact_marginals hT isProbabilityWeight_uniformWeight
    (mixtureCliqueTuples G T) (mixtureCliqueTuples_comp G) i (fun a _ => hgood a)
  refine ⟨ζ, hζ, ?_, ?_⟩
  · intro t ht
    have hmem : t ∈ mixtureCliqueTuples G T := by
      by_contra hnot
      exact ht (hsupp t hnot)
    obtain ⟨ω, hω⟩ := (mem_mixtureCliqueTuples G t).mp hmem
    exact ⟨hω.injective (G ω).toPalette_rainbow hk hkT, ω, hω⟩
  · intro j a
    convert hmarg j a using 1
    apply Finset.sum_congr rfl
    intro t _
    split_ifs <;> rfl

end SingletonTransfer.KGraph
