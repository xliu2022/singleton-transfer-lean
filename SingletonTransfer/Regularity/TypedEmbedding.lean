module

public import SingletonTransfer.Regularity.TypeMapCollisions

/-!
# Actual hypergraph embeddings along repeated cluster types

A locally satisfying assignment gives an actual embedding once collisions
among repeated types are removed. Every source vertex, including isolated
vertices, is retained and has the prescribed cluster projection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} {I : Type v} {V : I → Type w} [DecidableEq (Sigma V)]

/-- The actual unordered vertex set selected on a typed source face. -/
def typedLocalEdge (τ : J → I) {X : Finset J}
    (a : LocalVertices (fun j => V (τ j)) X) : Finset (Sigma V) :=
  Finset.univ.image fun j : X => (⟨τ j.val, a j⟩ : Sigma V)

/-- Restricting an assignment to a face and forgetting its order agrees
exactly with taking the image of that face under the typed vertex map. -/
theorem image_typedAssignment (τ : J → I) (x : ∀ j, V (τ j)) (X : Finset J) :
    X.image (typedAssignment τ x) = typedLocalEdge τ (globalRestrict x X) := by
  ext z
  simp only [typedLocalEdge, Finset.mem_image, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj, heq⟩
    exact ⟨⟨j, hj⟩, heq⟩
  · rintro ⟨j, heq⟩
    exact ⟨j.val, j.property, heq⟩

variable [DecidableEq J] {k : ℕ}

/-- Collision-free actual assignments preserve all vertices and all edges. -/
def embeddingOfTypedAssignment (F : KGraph k J) (G : KGraph k (Sigma V))
    (τ : J → I) (x : ∀ j, V (τ j))
    (hinj : Function.Injective (typedAssignment τ x))
    (hhost : ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges) :
    KGraph.Embedding F G where
  toFun := typedAssignment τ x
  injective := hinj
  map_edge X hX := by
    rw [image_typedAssignment]
    exact hhost X hX

omit [DecidableEq J] in
@[simp] theorem embeddingOfTypedAssignment_fst (F : KGraph k J)
    (G : KGraph k (Sigma V)) (τ : J → I) (x : ∀ j, V (τ j))
    (hinj : Function.Injective (typedAssignment τ x))
    (hhost : ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges) (j : J) :
    (embeddingOfTypedAssignment F G τ x hinj hhost j).fst = τ j := rfl

variable [Fintype J] [∀ i, Fintype (V i)]

omit [DecidableEq (Sigma V)] in
/-- All typed coordinates have n choices, irrespective of repetitions. -/
theorem card_uniform_typed_assignments (τ : J → I) {n : ℕ}
    (hcard : ∀ i, Fintype.card (V i) = n) :
    Fintype.card (∀ j, V (τ j)) = n ^ Fintype.card J := by
  rw [Fintype.card_congr (uniformClusterAssignmentEquiv τ hcard)]
  simp

/-- A sufficiently dense actual domain contains an embedding over any
prescribed type map, which need not itself be injective. -/
theorem exists_typed_embedding_of_dense_globalDomain
    (F : KGraph k J) (G : KGraph k (Sigma V)) (τ : J → I) {n : ℕ}
    (hn : 0 < n) (hcard : ∀ i, Fintype.card (V i) = n)
    (R : ∀ Y : Finset J, Finset (LocalVertices (fun j => V (τ j)) Y))
    (H : Finset (Finset J)) (hFH : F.edges ⊆ H)
    (hhost : ∀ X ∈ F.edges, ∀ a ∈ R X, typedLocalEdge τ a ∈ G.edges)
    {c : ℝ} (hcount : c * (n : ℝ) ^ Fintype.card J ≤ (globalDomain R H).card)
    (hsmall : ((Fintype.card J).choose 2 : ℝ) / n < c) :
    ∃ f : KGraph.Embedding F G, ∀ j, (f j).fst = τ j := by
  obtain ⟨x, hx, hinj⟩ := exists_injective_typedAssignment_of_density
    τ hn hcard (globalDomain R H) hcount hsmall
  have hedge : ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges := by
    intro X hX
    exact hhost X hX _ ((mem_globalDomain R H x).mp hx X (hFH hX))
  exact ⟨embeddingOfTypedAssignment F G τ x hinj hedge, fun _ => rfl⟩

end SingletonTransfer.Regularity.PartiteComplex
