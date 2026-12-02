module

public import SingletonTransfer.Cherry.ManuscriptEvaluationCoordinates
public import SingletonTransfer.Cherry.ManuscriptIncidenceObservation

/-! # Lemma 6.3 for the literal evaluation data and every larger order

The seed and the target count both use the manuscript's `(ij,ik,jk)`
convention. The original weights, evaluations and relations are retained.
Only the internal model passed to the proved observation theorem is reversed.
-/

@[expose] public section

namespace SingletonTransfer.Cherry

open Finset
universe u v

theorem exists_manuscript_evaluation_count_all_large_orders
    {ι : Type v} [Fintype ι] (h : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (h i)))
    (hF : ∀ i, (F i).edges.Nonempty)
    {d σ s : ℝ} (hσ : 0 < σ) (hσone : σ < 1) (hs : 0 < s) (hsone : s ≤ 1)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d - σ) →
        ∃ i, s ≤ (F i).manuscriptShadowPalette.homDensity P μ) :
    ∀ Q : ℕ, ∃ n : ℕ, 3 ≤ n ∧ ∀ N : ℕ, n ≤ N →
      ∀ (X : Type u) [Fintype X], ∀ T : EvaluationModel Q (Fin N) X,
        T.ManuscriptCompletionDense d → ∃ i, ∃ f : Fin (h i) ↪o Fin N,
          (((1 - σ / 4) ^ (univ.sup fun i => ((F i).edgeShadow 2).card) * s / 2) ^
            (univ.sup fun i => (F i).edges.card) / 2) ≤ T.manuscriptCountOn (F i) f := by
  intro Q
  obtain ⟨n,hn,hcount⟩ := exists_evaluation_count_of_manuscript_incidence_seeds.{u,v}
    h F hF hσ hσone hs hsone hseed Q
  refine ⟨n,hn,?_⟩
  intro N hnN X instX T hT
  let j := Fin.castLEOrderEmb hnN
  have hdegree : T.reverseRelations.CompletionDense d :=
    (T.manuscriptCompletionDense_iff_reverse d).mp hT
  obtain ⟨i,f,hf⟩ := hcount X (T.reverseRelations.reindex j) (hdegree.reindex j)
  refine ⟨i,f.trans j,?_⟩
  rw [EvaluationModel.countOn_reindex,EvaluationModel.countOn_reverseRelations] at hf
  exact hf

end SingletonTransfer.Cherry
