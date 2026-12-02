module

public import SingletonTransfer.Regularity.VertexRefinementClasses

/-!
# A real parent map from index-monochromatic retained classes

If every retained class has a constant old parent index, its actual joint
embedding factors through genuine coordinate embeddings into those old
classes. The parent map and all coordinate maps are constructed from the
given embedding; no geometric factorization is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

universe u v w z

variable {I : Type u} {J : Type v} {V : I → Type w} {W : J → Type z}

/-- Constancy of the actual parent index constructs the parent map and
coordinate embeddings factoring the exact original joint embedding. -/
theorem exists_vertexMap_of_parent_constancy [∀ j, Nonempty (W j)]
    (emb : Sigma W ↪ Sigma V)
    (hparent : ∀ j (x y : W j), (emb ⟨j, x⟩).1 = (emb ⟨j, y⟩).1) :
    ∃ (τ : J → I) (ι : ∀ j, W j ↪ V (τ j)),
      vertexMap τ ι = emb ∧ Function.Injective (vertexMap τ ι) := by
  classical
  let τ : J → I := fun j => (emb ⟨j, Classical.choice (inferInstance : Nonempty (W j))⟩).1
  have hτ (j : J) (x : W j) : (emb ⟨j, x⟩).1 = τ j :=
    hparent j x _
  let f (j : J) (x : W j) : V (τ j) := cast (congrArg V (hτ j x)) (emb ⟨j, x⟩).2
  have hcast {i j : I} (h : i = j) (x : V i) :
      (⟨j, cast (congrArg V h) x⟩ : Sigma V) = ⟨i, x⟩ := by
    cases h
    rfl
  have hread (j : J) (x : W j) : (⟨τ j, f j x⟩ : Sigma V) = emb ⟨j, x⟩ :=
    hcast (hτ j x) _
  have hf (j : J) : Function.Injective (f j) := by
    intro x y hxy
    have he : emb ⟨j, x⟩ = emb ⟨j, y⟩ :=
      (hread j x).symm.trans ((congrArg (Sigma.mk (τ j)) hxy).trans (hread j y))
    have hxy' := emb.injective he
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and] using hxy'
  let ι : ∀ j, W j ↪ V (τ j) := fun j => ⟨f j, hf j⟩
  have heq : vertexMap τ ι = emb := by
    funext x
    exact hread x.1 x.2
  exact ⟨τ, ι, heq, heq.symm ▸ emb.injective⟩

end SingletonTransfer.Regularity.VertexRefinement
