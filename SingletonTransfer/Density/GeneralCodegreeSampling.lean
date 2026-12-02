module

public import SingletonTransfer.Density.GeneralCodegreeExtremal
public import SingletonTransfer.Density.GeneralCodegreeSample

/-! Unconditional sampling and convergence of arbitrary-uniformity family codegrees. -/

@[expose] public section

namespace SingletonTransfer.GeneralCodegreeDensity

open KGraph TestSystem

variable {k : ℕ}

theorem sampling_statement (f : Fin k) : SamplingStatement k := by
  intro a _ha0 ha1 ε hε
  let γ : ℝ := min ε 1
  have hγ : 0 < γ := lt_min hε zero_lt_one
  have hγ1 : γ ≤ 1 := min_le_right _ _
  have hγε : γ ≤ ε := min_le_left _ _
  obtain ⟨M,hM⟩ := SamplingBounds.eventually_small_prefix_failure (k-1) 1 ((k-1)^2) hγ
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨δ,hδ,N,hN⟩ := hM m hm
  refine ⟨N,?_⟩
  intro n hn G hG
  obtain ⟨hnpos,hmcond,hbudget⟩ := hN n hn
  let : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  have hmin : G.HasMinCodegree (a*Fintype.card (Fin n)) := by
    simpa only [Fintype.card_fin] using hG
  have hbad : SamplingProbability.finiteProb (fun x : OtherPositions f → Fin n =>
      ¬ a*Fintype.card (Fin n) ≤ (G.completions f x).card) ≤
      δ+((k-1 : ℕ) : ℝ)^2/Fintype.card (Fin n) := by
    apply (G.minCodegree_bad_prefix_bound f hmin).trans
    linarith only [hδ]
  have hb' : (m : ℝ)^2/Fintype.card (Fin n) + (m : ℝ)^(k-1)*
      (δ+((k-1 : ℕ) : ℝ)^2/Fintype.card (Fin n)+Real.exp (-γ^2*(m : ℝ)/2)) < 1 := by
    simpa only [Nat.cast_one,one_mul,Nat.cast_pow,Fintype.card_fin] using hbudget
  obtain ⟨g,hg⟩ := G.sample_of_prefix_budget f m ha1 hγ hγ1
    (show 0 ≤ δ+((k-1 : ℕ) : ℝ)^2/Fintype.card (Fin n) by positivity)
    hmcond hbad hb'
  refine ⟨G.clone g,⟨G.cloneEmbedding g g.injective⟩,?_⟩
  exact hg.mono (mul_le_mul_of_nonneg_right (sub_le_sub_left hγε a) (Nat.cast_nonneg _))

universe u v
variable {ι : Type u} {C : ι → Type v}

theorem tendsto_finiteDensity {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (f : Fin k) :
    Filter.Tendsto (finiteDensity F) Filter.atTop (nhds (density F)) :=
  tendsto_finiteDensity_of_sampling (sampling_statement f) hF

end SingletonTransfer.GeneralCodegreeDensity
