module

public import SingletonTransfer.Cherry.TensorCriterion
public import SingletonTransfer.Cherry.ReducedTensorModel

/-! The actual reduced embedding criterion has no approximation or counting premise. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

universe v
attribute [local instance] Classical.propDecidable

theorem exists_reduced_embedding_from_seed
    {ι : Type v} (r : ι → ℕ) (F : ∀ i, KGraph 3 (Fin (r i+2)))
    (mmax hmax E : ℕ)
    (hm : ∀ i, Fintype.card (Face 2 (Fin (r i+2))) ≤ mmax)
    (hr : ∀ i, r i ≤ hmax) (hE : ∀ i, (F i).edges.card ≤ E)
    {d τ s : ℝ} (hτ : 0 < τ) (hτone : τ < 1) (hs : 0 < s)
    (hseed : ∀ (C : Type) [Fintype C] (P : Palette 3 C) (μ : C → ℝ),
      Palette.IsProbabilityWeight μ → P.CompletionDegreeAtLeast μ (d-2*τ) →
        ∃ i, s ≤ (F i).facePalette.homDensity P μ) :
    ∃ n : ℕ, 3 ≤ n ∧ ∀ R : ReducedGraph 3 (Fin n), R.CompletionDense d →
      ∃ i, Nonempty (ReducedGraph.Embedding (F i) R) := by
  obtain ⟨n,hn,h⟩ := exists_positive_tensor_count.{0,v} r F mmax hmax E hm hr hE hτ hτone hs hseed
  refine ⟨n,hn,?_⟩
  intro R hR
  let : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)
  obtain ⟨i,f,hcount⟩ := h R.PairSample R.tensorModel hR.tensorModel
  exact ⟨i,R.embedding_of_tensor_count_pos (F i) f hcount⟩

end SingletonTransfer.Cherry
