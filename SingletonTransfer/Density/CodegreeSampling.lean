module

public import SingletonTransfer.Density.Extremal
public import SingletonTransfer.Density.SampledGraph
public import SingletonTransfer.Density.SamplingBounds
public import SingletonTransfer.Density.SamplingExistence

/-!
# Sampling codegrees and the ordinary extremal limit

The probability lemma selects an injective sample. The graph on the sample
uses exactly the induced edge relation. The sample order depends only on the
error, and the host cutoff is chosen afterwards.
-/

@[expose] public section

namespace SingletonTransfer.CodegreeSampling

open ThreeGraph

universe u
variable {V : Type u} [DecidableEq V] [Fintype V] [Nonempty V]

/-- A sample satisfying the probabilistic bound gives an induced graph of the
prescribed order with the required minimum codegree. -/
theorem sample_of_small_failure (G : ThreeGraph V) (m : ℕ) {a ε : ℝ}
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (he0 : 0 < ε) (he1 : ε ≤ 1)
    (hm : 4 / ε ≤ (m : ℝ))
    (hprob : (m : ℝ)^2 * (Real.exp (-ε^2 * (m : ℝ) / 2) +
      1 / (Fintype.card V : ℝ)) < 1)
    (hG : G.HasMinCodegree (a * Fintype.card V)) :
    ∃ f : Fin m ↪ V, (G.pullback f).HasMinCodegree ((a - ε) * m) := by
  obtain ⟨f,hf⟩ := SamplingProbability.exists_injective_sample G.neighbors m
    ha0 ha1 he0 he1 hm hprob (fun x y hxy => hG x y hxy)
  refine ⟨f, ?_⟩
  intro x y hxy
  rw [codegree_pullback]
  exact hf x y hxy

/-- The unconditional finite sampling statement, with all quantifiers in the
order required by the extremal-limit argument. -/
theorem sampling_statement : CodegreeDensity.SamplingStatement := by
  intro a ha0 ha1 ε he
  let δ : ℝ := min ε 1
  have hd0 : 0 < δ := lt_min he zero_lt_one
  have hd1 : δ ≤ 1 := min_le_right _ _
  have hde : δ ≤ ε := min_le_left _ _
  obtain ⟨M,hM⟩ := SamplingBounds.eventually_small_failure hd0
  refine ⟨M, ?_⟩
  intro m hm
  obtain ⟨N,hN⟩ := hM m hm
  refine ⟨N, ?_⟩
  intro n hn G hG
  obtain ⟨hnpos,hm4,hprob⟩ := hN n hn
  have : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  obtain ⟨f,hf⟩ := sample_of_small_failure G m ha0 ha1 hd0 hd1 hm4
    (by simpa using hprob) (by simpa using hG)
  refine ⟨G.pullback f, ⟨G.pullbackEmbedding f⟩, ?_⟩
  exact hf.mono (mul_le_mul_of_nonneg_right (sub_le_sub_left hde a) (Nat.cast_nonneg m))

end SingletonTransfer.CodegreeSampling
