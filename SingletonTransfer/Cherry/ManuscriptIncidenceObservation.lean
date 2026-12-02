module

public import SingletonTransfer.Cherry.ManuscriptObservation
public import SingletonTransfer.Palette.ManuscriptIncidenceCounts
public import SingletonTransfer.Density.CherryCountingCriterion

/-! The manuscript's exact observation constant and density criterion
with seeds on its actual ordered shadow-incidence relation. -/

@[expose] public section

namespace SingletonTransfer.Cherry

open Finset
universe u v

theorem exists_evaluation_count_of_manuscript_incidence_seeds
    {ι : Type v} [Fintype ι] (h : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (h i)))
    (hF : ∀ i, (F i).edges.Nonempty)
    {d σ s : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hs : 0 < s) (hsone : s ≤ 1)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d - σ) →
        ∃ i, s ≤ (F i).manuscriptShadowPalette.homDensity P μ) :
    let m := univ.sup fun i => ((F i).edgeShadow 2).card
    let E := univ.sup fun i => (F i).edges.card
    ∀ Q : ℕ, ∃ n : ℕ, 3 ≤ n ∧
      ∀ (X : Type u) [Fintype X], ∀ T : EvaluationModel Q (Fin n) X,
        T.CompletionDense d → ∃ i, ∃ f : Fin (h i) ↪o Fin n,
          (((1 - σ / 4)^m * s / 2)^E / 2) ≤ T.countOn (F i) f := by
  apply exists_evaluation_count_at_manuscript_constants_order h F hF hσ hσone hs hsone
  intro C _ P μ hμ hP
  classical
  obtain ⟨i,hi⟩ := hseed C (P.permutePositions Fin.revPerm) μ hμ
    (hP.permutePositions Fin.revPerm)
  exact ⟨i,by simpa only [KGraph.manuscriptShadow_homDensity_reverse _ _ hμ] using hi⟩

end SingletonTransfer.Cherry

namespace SingletonTransfer.CherryDensity

universe u

theorem density_le_of_manuscript_incidence_count_seeds
    {ι : Type u} [Fintype ι] (h : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (h i)))
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ}
    (hseed : ∀ s : ℝ, a < s → ∃ c : ℝ, 0 < c ∧
      ∀ (V : Type) [Fintype V] (P : Palette 3 V) (μ : V → ℝ),
        Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ s →
          ∃ i, c ≤ (F i).manuscriptShadowPalette.homDensity P μ) :
    density F ≤ a := by
  apply density_le_of_ordered_palette_count_seeds F hF
  intro s hs
  obtain ⟨c,hc,hse⟩ := hseed s hs
  refine ⟨c,hc,?_⟩
  intro V _ P μ hμ hP
  classical
  obtain ⟨i,hi⟩ := hse V (P.permutePositions Fin.revPerm) μ hμ
    (hP.permutePositions Fin.revPerm)
  exact ⟨i,by simpa only [KGraph.manuscriptShadow_homDensity_reverse _ _ hμ] using hi⟩

end SingletonTransfer.CherryDensity
