module

public import SingletonTransfer.Regularity.RankCountingParameters
public import SingletonTransfer.Regularity.RankCleanedEmbedding
public import SingletonTransfer.Regularity.RankHostCleaningBudget
public import SingletonTransfer.Regularity.RetainedPartiteCopies

/-!
# Few original partite copies force the cleaned graph to be partite-free

A surviving copy lifts through the actual retained parent classes, gives
one coherent reduced embedding, and hence forces a positive counted
family of original partite copies. Every map in this counted family is
distinct, and isolated target vertices are retained throughout.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] {V : I → Type v}
  [∀ i, Fintype (V i)] {r : ℕ} {F : KGraph (r + 2) I} {τ : ℝ}

/-- The cleaned original graph has no partite copy when the original
copy count is smaller than the explicit actual strong-counting bound. -/
theorem RankCountingParameters.cleanedGraph_partite_free
    (parameters : RankCountingParameters.{u, w} r F τ)
    (S : RankHostGeometry.{w, max u v} r (Sigma V))
    [DecidableEq (Sigma S.Vertex)]
    (parent : S.Index → I) (hparent : ∀ x, (S.embedding x).fst = parent x.fst)
    (hsurj : Function.Surjective parent)
    (G : KGraph (r + 2) (Sigma V))
    (hgood : S.Good (parameters.tests S.alphabet)
      (fun _ => parameters.lowerError S.alphabet) (1 / 2))
    (horder : parameters.cutoff S.alphabet ≤ S.order)
    (hsmall : ((KGraph.partiteEmbeddingFunctions F G).card : ℝ) <
      fixedBoundaryCopyCoefficient F S.alphabet τ * (S.order : ℝ) ^ Fintype.card I) :
    KGraph.partiteEmbeddingFunctions F
      (S.cleanedGraph G (parameters.tests S.alphabet) parameters.topError τ) = ∅ := by
  let : ∀ j, Nonempty (S.Vertex j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [S.class_card j]; exact S.order_pos)
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro f hf
  obtain ⟨hfinj, hfedge, hfpart⟩ := KGraph.mem_partiteEmbeddingFunctions.mp hf
  let fembed : KGraph.Embedding F
      (S.cleanedGraph G (parameters.tests S.alphabet) parameters.topError τ) :=
    { toFun := f, injective := hfinj, map_edge := hfedge }
  obtain ⟨g, hgparent⟩ := lift_partiteEmbedding_to_retained S.embedding parent hparent hsurj
    (S.hierarchy.cleanedHostRelations (k := r + 2) (G.clone S.embedding)
      (parameters.tests S.alphabet) parameters.topError τ) F fembed hfpart
  have hginj : Function.Injective fun i => (g i).fst := by
    intro i j hij
    exact (hgparent i).symm.trans ((congrArg parent hij).trans (hgparent j))
  have htop := hgood.2.2.2.1.topLabel_surjective (by norm_num : (1 / 2 : ℝ) < 1)
  obtain ⟨p, e, he⟩ := S.hierarchy.exists_reduced_embedding_of_cleanedHost_embedding (r := r)
    (S.alphabet_pos_all (r + 1)) htop (G.clone S.embedding)
    (parameters.tests S.alphabet) parameters.topError τ F g hginj
  obtain ⟨E, hEcount, hEtype⟩ := parameters.count_of_geometry S hgood horder
    htop (G.clone S.embedding) p (S.alphabet_pos_all (r + 1)) e
  have htype (i : I) : parent (e.vertexMap i) = i := by rw [he, hgparent]
  have hcard := card_typedEmbeddings_le_partiteEmbeddingFunctions S.embedding parent hparent
    F G e.vertexMap htype E hEtype
  exact (not_lt_of_ge (hEcount.trans (Nat.cast_le.mpr hcard))) hsmall

end SingletonTransfer.Regularity.ComplexPartition
