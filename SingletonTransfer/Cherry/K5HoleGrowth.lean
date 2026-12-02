module

public import SingletonTransfer.Cherry.K5HoleGrowthConstruction

/-! The full hole-growth alternative of Lemma 4.17. The input accuracy
is chosen independently of the index and vertex types. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open Finset K5Averaging Palette WeightedKernel

universe u v
attribute [local instance] Classical.propDecidable

/-- Either two almost disjoint holes acquire a uniform increase in their
union mass, or every orientation of their bad cherries is rare. -/
theorem exists_hole_growth {error ε γ : ℝ}
    (herror : 0 < error) (hγ : 0 < γ) (hγε : γ ≤ ε) (t : ℕ) :
    ∃ ν : ℝ, 0 < ν ∧ ν ≤ error ∧ ∃ N : ℕ,
      ∀ (I : Type u) [LinearOrder I] (X : Type v) [Fintype X]
        (A : PairSystem I X) (μ : X → ℝ), IsProbabilityWeight μ →
        ∀ (J : Finset I) (Φ Ψ : PairSet I X), N ≤ J.card → A.Wicked μ ε →
        A.Hole μ J Φ ν (1 / 3 + ε) → A.Hole μ J Ψ ν (1 / 3 + ε) →
        DisjointAt μ J Φ Ψ ε →
        ∃ K : Finset I, K ⊆ J ∧ t ≤ K.card ∧
          ((∃ Φ' Ψ' : PairSet I X,
              A.Hole μ K Φ' error (1 / 3 + ε) ∧
              A.Hole μ K Ψ' error (1 / 3 + ε) ∧
              DisjointAt μ K Φ' Ψ' ε ∧
              ∀ i ∈ K, ∀ j ∈ K, i ≠ j →
                mass μ (Φ i j ∪ Ψ i j) + γ / 2 ≤ mass μ (Φ' i j ∪ Ψ' i j)) ∨
            A.FewBadCherries μ K Φ Ψ γ error) := by
  classical
  have hε : 0 < ε := hγ.trans_le hγε
  obtain ⟨δ, hδ, hδerror, M, hstep⟩ :=
    exists_union_growth_step.{u,v} (γ := γ) herror hε t
  obtain ⟨p, hgeom⟩ :=
    exists_growth_hole_from_transversals.{u,v} M hδ hγ hγε
  obtain ⟨σ, hσ, n, hsample⟩ :=
    exists_inside_avoiding_bad_transversals.{u,v} p
      (by positivity : 0 < error / 2) hγ hε
  let ν := min δ σ
  have hνδ : ν ≤ δ := min_le_left _ _
  have hνσ : ν ≤ σ := min_le_right _ _
  obtain ⟨N, hRam⟩ := exists_bad_cherry_homogeneous.{u,v} (max t n)
  refine ⟨ν, lt_min hδ hσ, hνδ.trans hδerror, N, ?_⟩
  intro I instI X instX A μ hμ J Φ Ψ hJ hwicked hΦ hΨ hdisj
  obtain ⟨K, hKJ, hK, hgood | ⟨r, b, hbad⟩⟩ :=
    hRam I X A μ hμ J Φ Ψ γ error hJ
  · exact ⟨K, hKJ, by omega, Or.inr hgood⟩
  · let H := chooseHole Φ Ψ b
    let H' := chooseHole Ψ Φ b
    have hH : A.Hole μ K H σ (1 / 3 + ε) := by
      cases b
      · exact (hΨ.restrict hKJ).mono hνσ le_rfl
      · exact (hΦ.restrict hKJ).mono hνσ le_rfl
    obtain ⟨L, hLK, hL, T, hsym, hmem, hcompletion, havoid⟩ :=
      hsample I X A μ hμ K H H' r (by omega) hH
        (fun i hi j hj k hk hij hjk => (hbad i hi j hj k hk hij hjk).le)
    have hcomp : ∀ i ∈ L, ∀ j ∈ L, ∀ k ∈ L, i < j → j < k →
        γ / 2 ≤ A.growthCompletionMass μ Φ Ψ T r i j k := by
      intro i hi j hj k hk hij hjk
      have hc := hcompletion i hi j hj k hk hij hjk
      cases b
      · change γ / 2 ≤ A.growthCompletionMass μ Ψ Φ T r i j k at hc
        rw [A.growthCompletionMass_symm μ Ψ Φ T r i j k] at hc
        exact hc
      · exact hc
    obtain ⟨U, hUL, hU, Ω, hΩ, hout⟩ :=
      hgeom I X A μ hμ L Φ Ψ H T r (by omega) hwicked
        (hH.1.restrict hLK) hsym hmem havoid hcomp
    have hUJ : U ⊆ J := hUL.trans (hLK.trans hKJ)
    obtain ⟨W, hWU, hW, Φ', Ψ', hΦ', hΨ', hdisj', hgain⟩ :=
      hstep I X A μ hμ U Φ Ψ Ω (by omega) hwicked
        ((hΦ.restrict hUJ).mono hνδ le_rfl)
        ((hΨ.restrict hUJ).mono hνδ le_rfl) hΩ (hdisj.restrict hUJ) hout
    exact ⟨W, hWU.trans hUJ, hW, Or.inl ⟨Φ', Ψ', hΦ', hΨ', hdisj', hgain⟩⟩

end SingletonTransfer.Cherry.PairSystem
