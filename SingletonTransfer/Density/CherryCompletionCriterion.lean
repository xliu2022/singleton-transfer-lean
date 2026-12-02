module

public import SingletonTransfer.Density.CherryReducedApproximation
public import SingletonTransfer.Cherry.K5CompletionSample

/-!
# A completion-forcing criterion for actual cherry density

Near-completion approximation is followed by a genuine finite labelled
sample.  Both its length and exceptional-pair tolerance are fixed before
the host and its regularity alphabet.  Forbidden freeness survives the
sample by projection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CherryDensity

open Cherry.K5Sampling

universe u v
variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

theorem density_le_of_reduced_completion_forcing
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    {a : ℝ} (ha : 0 ≤ a)
    (hforce : ∀ ε : ℝ, 0 < ε → ∃ t : ℕ, 3 ≤ t ∧
      ∀ R : ReducedGraph 3 (Fin t), R.CompletionDense (a + ε) →
        ¬ ReducedGraph.FreeFamily F R) :
    density F ≤ a := by
  apply TestDensity.density_le hF
  intro d hd
  by_contra hnot
  have had : a < d := lt_of_not_ge hnot
  let δ : ℝ := (d - a) / 3
  have hδ : 0 < δ := div_pos (sub_pos.mpr had) (by norm_num)
  obtain ⟨t, ht, hforcing⟩ := hforce δ hδ
  obtain ⟨ℓ, hℓ, τ, hτ, hsample⟩ :=
    exists_completion_dense_sample_parameters (I := Fin t) hδ
  obtain ⟨error, herror, N, happrox⟩ := nearCompletionReducedApproximation
    F hF (ha.trans_lt had) hd.2.1 hδ hτ t ht
  obtain ⟨n, hn, G, hGfree, hGdense⟩ := hd.2.2 error herror N
  obtain ⟨M, hM, B, hB, hBfree⟩ := happrox n hn G hGfree hGdense
  obtain ⟨σ, hσ⟩ := hsample M hM B (d - δ) hB
  have hdegree : a + δ = (d - δ) - δ := by dsimp only [δ]; ring
  rw [← hdegree] at hσ
  exact hforcing _ hσ (sampledGraph_freeFamily hM hℓ B σ hBfree)

end SingletonTransfer.CherryDensity
