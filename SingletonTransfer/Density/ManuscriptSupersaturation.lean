module

public import SingletonTransfer.Density.HypergraphSupersaturation

/-! The unrestricted `a > π` quantifier in manuscript Lemma 4.2. -/

@[expose] public section

namespace SingletonTransfer.TestDensity

open KGraph

universe u v

theorem exists_supersaturation_above_density {k : ℕ} {ι : Type u} [Fintype ι]
    {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) {d : ℝ}
    (hd : density F S < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n), G.TestDense S d η →
        ∃ i, δ * (n : ℝ) ^ Fintype.card (C i) <
          ((embeddingFunctions (F i) G).card : ℝ) := by
  by_cases hd1 : d ≤ 1
  · exact exists_supersaturation F hk hF S hd hd1
  · have h1d : 1 < d := lt_of_not_ge hd1
    refine ⟨(d - 1) / 2, by linarith only [h1d], 1, by norm_num,
      1, by omega, ?_⟩
    intro n hn G hG
    have hnpos : 0 < Fintype.card (Fin n) := by simpa only [Fintype.card_fin] using (show 0 < n by omega)
    have hlower := hG.uniformValue_lower hnpos
    have hupper := G.uniformValue_le_one hnpos
    exfalso
    linarith only [hlower, hupper, h1d]

end SingletonTransfer.TestDensity
