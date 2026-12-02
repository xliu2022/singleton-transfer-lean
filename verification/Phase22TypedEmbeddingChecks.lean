module

public import SingletonTransfer.Regularity.StrongTypedEmbedding
public import SingletonTransfer.Hypergraph.EdgeDensity

/-! Actual typed edge images and embeddings retaining isolated source vertices. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase22TypedEmbeddingChecks

open LocalVertices PartiteComplex

attribute [local instance] Classical.propDecidable

-- A repeated type map can still give a genuinely injective actual map.
example : Function.Injective (typedAssignment (V := fun _ : Unit => Fin 3)
    (fun _ : Fin 3 => ()) (fun j => j)) := by
  intro i j hij
  exact congrArg (fun z : Sigma (fun _ : Unit => Fin 3) => z.2) hij

-- All three isolated source vertices survive, even in a single host cluster.
example : ∃ f : KGraph.Embedding (KGraph.empty 2 (Fin 3))
    (KGraph.empty 2 (Sigma (fun _ : Unit => Fin 3))),
    (∀ j, (f j).fst = ()) ∧ f 0 ≠ f 1 := by
  have hinj : Function.Injective (typedAssignment (V := fun _ : Unit => Fin 3)
      (fun _ : Fin 3 => ()) (fun j => j)) := by
    intro i j hij
    exact congrArg (fun z : Sigma (fun _ : Unit => Fin 3) => z.2) hij
  let f := embeddingOfTypedAssignment (KGraph.empty 2 (Fin 3))
    (KGraph.empty 2 (Sigma (fun _ : Unit => Fin 3))) (fun _ => ()) (fun j => j)
    hinj (by simp [KGraph.empty])
  refine ⟨f, fun _ => rfl, ?_⟩
  intro h
  have hbad := f.injective h
  norm_num at hbad

-- Reading a local source edge is exactly its image under the typed map.
example {J I : Type} {V : I → Type} [DecidableEq (Sigma V)]
    (τ : J → I) (x : ∀ j, V (τ j)) (X : Finset J) :
    X.image (typedAssignment τ x) = typedLocalEdge τ (globalRestrict x X) :=
  image_typedAssignment τ x X

-- The full strong theorem also handles an empty edge set with three
-- isolated source vertices, all assigned to the same host cluster.
example : ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
    ∃ f : KGraph.Embedding (KGraph.empty 2 (Fin 3))
      (KGraph.empty 2 (Sigma (fun _ : Unit => Fin n))),
      ∀ j, (f j).fst = () := by
  obtain ⟨δ, _hδ, hδspec⟩ := exists_top_tolerance_for_strong_typed_embedding
    (KGraph.empty 2 (Fin 3)) ∅ (by decide) (by simp) downClosed_empty
    (by simp) (by simp [KGraph.empty]) (dmin := 1) (by norm_num)
  obtain ⟨η, _hη, Q, _hQ, N, hN, hspec⟩ := hδspec (fun _ => 1) (by simp)
  refine ⟨N, hN, fun n hn => ?_⟩
  exact hspec n hn Unit (fun _ => Fin n) (fun _ => Fintype.card_fin n)
    (fun _ => ()) (fun _ => Finset.univ)
    (KGraph.empty 2 (Sigma (fun _ : Unit => Fin n))) (fun _ => 1)
    (by simp [KGraph.empty]) (by simp) (by simp [KGraph.empty]) (by simp [KGraph.empty])

end SingletonTransfer.Regularity.Phase22TypedEmbeddingChecks
