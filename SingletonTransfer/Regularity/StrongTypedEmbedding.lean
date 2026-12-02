module

public import SingletonTransfer.Regularity.StrongTopCounting
public import SingletonTransfer.Regularity.TypedEmbedding

/-!
# Strong actual embeddings with repeated cluster types

The top tolerance is chosen before all lower densities. Those densities
then determine a lower tolerance, a common top test count, and an order
cutoff. Counting followed by collision removal produces an actual graph
embedding with the prescribed, possibly noninjective, cluster projection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} [LinearOrder J] [Fintype J] {k : ℕ}

/-- A genuine strong embedding theorem whose top tolerance precedes the
lower densities. The later size threshold handles repeated types and all
isolated source vertices. No overlap estimate remains an input. -/
theorem exists_top_tolerance_for_strong_typed_embedding
    (F : KGraph k J) (L : Finset (Finset J)) (hk : 0 < k)
    (hpos : ∀ Y ∈ L, 0 < Y.card) (hclosed : DownClosed L)
    (hL : ∀ Y ∈ L, Y.card < k)
    (hfaces : ∀ X ∈ F.edges, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    {dmin : ℝ} (hdmin : 0 < dmin) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ dlow : Finset J → ℝ,
      (∀ Y ∈ L, dlow Y ∈ Set.Ioc (0 : ℝ) 1) →
      ∃ η : ℝ, 0 < η ∧ ∃ Q : ℕ, 0 < Q ∧ ∃ N : ℕ, 0 < N ∧
        ∀ n : ℕ, N ≤ n →
          ∀ (I : Type v) (V : I → Type w) [∀ i, Fintype (V i)] [DecidableEq (Sigma V)],
            (∀ i, Fintype.card (V i) = n) → ∀ τ : J → I,
              ∀ (R : ∀ Y : Finset J, Finset (LocalVertices (fun j => V (τ j)) Y))
                (G : KGraph k (Sigma V)) (dtop : Finset J → ℝ),
                (∀ X ∈ F.edges, dtop X ∈ Set.Icc dmin 1) →
                (∀ Y ∈ L, RegularOn (R Y) (lowerDomain R Y)
                  (FacePartition.FaceTest 1 (⟨Y, rfl⟩ : Face Y.card J)) (dlow Y) η) →
                (∀ X ∈ F.edges, RegularOn (R X) (lowerDomain R X)
                  (FacePartition.FaceTest Q (⟨X, rfl⟩ : Face X.card J)) (dtop X) δ) →
                (∀ X ∈ F.edges, ∀ a ∈ R X, typedLocalEdge τ a ∈ G.edges) →
                ∃ f : KGraph.Embedding F G, ∀ j, (f j).fst = τ j := by
  obtain ⟨δ, hδ, hδspec⟩ := exists_top_tolerance_for_strong_counting.{u, w}
    L F.edges hk hpos hclosed hL F.uniform hfaces hdmin
  refine ⟨δ, hδ, fun dlow hdlow => ?_⟩
  obtain ⟨η, hη, Q, hQ, hcount⟩ := hδspec dlow hdlow
  let c : ℝ := (1 / 2 : ℝ) * dmin ^ F.edges.card * ∏ Y ∈ L, dlow Y
  have hp : 0 < ∏ Y ∈ L, dlow Y :=
    Finset.prod_pos fun Y hY => (hdlow Y hY).1
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (pow_pos hdmin _)) hp
  obtain ⟨N, hN, hNspec⟩ := exists_injective_typedAssignment_bound.{u, v, w} (J := J) hc
  refine ⟨η, hη, Q, hQ, N, hN, ?_⟩
  intro n hn I V _ _ hcard τ R G dtop hdtop hlowreg htopreg hhost
  have hnpos : 0 < n := hN.trans_le hn
  let : ∀ i, Nonempty (V i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [hcard i]; exact hnpos)
  have ht := hcount (fun j => V (τ j)) R dtop hdtop hlowreg htopreg
  have hvolume : (Fintype.card (∀ j, V (τ j)) : ℝ) = (n : ℝ) ^ Fintype.card J := by
    exact_mod_cast card_uniform_typed_assignments τ hcard
  have hbound : c * (n : ℝ) ^ Fintype.card J ≤ (globalDomain R (L ∪ F.edges)).card := by
    dsimp only [c]
    rw [← hvolume]
    exact ht.2.1
  obtain ⟨x, hx, hinj⟩ := hNspec n hn I V hcard τ (globalDomain R (L ∪ F.edges)) hbound
  have hedge : ∀ X ∈ F.edges, typedLocalEdge τ (globalRestrict x X) ∈ G.edges := by
    intro X hX
    exact hhost X hX _ ((mem_globalDomain R (L ∪ F.edges) x).mp hx X
      (Finset.mem_union_right L hX))
  exact ⟨embeddingOfTypedAssignment F G τ x hinj hedge, fun _ => rfl⟩

end SingletonTransfer.Regularity.PartiteComplex
