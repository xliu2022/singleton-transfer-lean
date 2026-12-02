module

public import SingletonTransfer.Density.DirectedExtremal
public import SingletonTransfer.Density.DirectedSampling

/-! The extremal directed minimum-codegree limit exists for every forbidden family. -/

@[expose] public section

namespace SingletonTransfer.DirectedDensity

open Palette

theorem sampling_statement : SamplingStatement := by
  intro a _ha0 ha1 ε hε
  let γ : ℝ := min ε 1
  have hγ : 0 < γ := lt_min hε zero_lt_one
  have hγ1 : γ ≤ 1 := min_le_right _ _
  have hγε : γ ≤ ε := min_le_left _ _
  obtain ⟨M,hM⟩ := SamplingBounds.eventually_small_prefix_failure 2 3 4 hγ
  refine ⟨M,?_⟩
  intro m hm
  obtain ⟨δ,hδ,N,hN⟩ := hM m hm
  refine ⟨N,?_⟩
  intro n hn P _hR hP
  obtain ⟨hnpos,hmcond,hbudget⟩ := hN n hn
  let : Nonempty (Fin n) := ⟨⟨0,hnpos⟩⟩
  norm_num only [Nat.cast_ofNat] at hmcond hbudget
  have hbudget' : (m : ℝ)^2/Fintype.card (Fin n) + 3*(m : ℝ)^2*
      (4/Fintype.card (Fin n)+Real.exp (-γ^2*(m : ℝ)/2)) < 1 := by
    simp only [Fintype.card_fin]
    have hmul : 0 ≤ 3*(m : ℝ)^2*δ := by positivity
    nlinarith only [hbudget,hmul]
  obtain ⟨g,hg⟩ := P.exists_directed_sample m ha1 hγ hγ1 hmcond hbudget'
    (by simpa only [Fintype.card_fin] using hP)
  refine ⟨sampledRainbow P g,sampledRainbow_rainbow P g,
    ⟨sampledRainbowEmbedding P g⟩,?_⟩
  exact hg.mono (mul_le_mul_of_nonneg_right (sub_le_sub_left hγε a) (Nat.cast_nonneg _))

universe u v
variable {ι : Type u} {C : ι → Type v}

theorem tendsto_finiteDensity {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) :
    Filter.Tendsto (finiteDensity F) Filter.atTop (nhds (density F)) :=
  tendsto_finiteDensity_of_sampling sampling_statement hF

end SingletonTransfer.DirectedDensity
