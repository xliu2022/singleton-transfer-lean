module

public import SingletonTransfer.Regularity.StrongTopCounting
public import SingletonTransfer.Regularity.TypedAssignmentCounts

/-!
# Proportional counts of actual embeddings with repeated types

The same density-independent top tolerance supplies a positive proportion
of globally injective satisfying assignments. Their associated labelled
embeddings are all distinct, and retain every prescribed type projection.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PartiteComplex

open scoped BigOperators
open LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

variable {J : Type u} [LinearOrder J] [Fintype J] {k : ℕ}

/-- A quarter-product lower bound for injective satisfying assignments
and for a finite family of distinct actual labelled embeddings. The top
tolerance is chosen before all lower densities, and the later order cutoff
precedes every host, type map and actual relation system. -/
theorem exists_top_tolerance_for_strong_typed_counting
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
                (1 / 4 : ℝ) * dmin ^ F.edges.card * (∏ Y ∈ L, dlow Y) *
                    (n : ℝ) ^ Fintype.card J ≤
                  (((globalDomain R (L ∪ F.edges)).filter fun x =>
                    Function.Injective (typedAssignment τ x)).card : ℝ) ∧
                ∃ E : Finset (KGraph.Embedding F G),
                  (1 / 4 : ℝ) * dmin ^ F.edges.card * (∏ Y ∈ L, dlow Y) *
                      (n : ℝ) ^ Fintype.card J ≤ E.card ∧
                  ∀ f ∈ E, ∀ j, (f j).fst = τ j := by
  obtain ⟨δ, hδ, hδspec⟩ := exists_top_tolerance_for_strong_counting.{u, w}
    L F.edges hk hpos hclosed hL F.uniform hfaces hdmin
  refine ⟨δ, hδ, fun dlow hdlow => ?_⟩
  obtain ⟨η, hη, Q, hQ, hcount⟩ := hδspec dlow hdlow
  let c : ℝ := (1 / 2 : ℝ) * dmin ^ F.edges.card * ∏ Y ∈ L, dlow Y
  have hp : 0 < ∏ Y ∈ L, dlow Y :=
    Finset.prod_pos fun Y hY => (hdlow Y hY).1
  have hc : 0 < c := mul_pos (mul_pos (by norm_num) (pow_pos hdmin _)) hp
  obtain ⟨N, hN, hNspec⟩ := exists_injective_typedAssignment_count_bound.{u, v, w} (J := J) hc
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
  let A := (globalDomain R (L ∪ F.edges)).filter fun x =>
    Function.Injective (typedAssignment τ x)
  have hgood : (1 / 4 : ℝ) * dmin ^ F.edges.card * (∏ Y ∈ L, dlow Y) *
      (n : ℝ) ^ Fintype.card J ≤ A.card := by
    have h := hNspec n hn I V hcard τ (globalDomain R (L ∪ F.edges)) hbound
    convert h using 1
    · dsimp only [c]
      ring
    · congr 2
      ext x
      simp only [A, Finset.mem_filter]
  have hinj : ∀ x ∈ A, Function.Injective (typedAssignment τ x) :=
    fun _ hx => (Finset.mem_filter.mp hx).2
  have hedge : ∀ x ∈ A, ∀ X ∈ F.edges,
      typedLocalEdge τ (globalRestrict x X) ∈ G.edges := by
    intro x hx X hX
    exact hhost X hX _ ((mem_globalDomain R (L ∪ F.edges) x).mp
      (Finset.mem_filter.mp hx).1 X (Finset.mem_union_right L hX))
  refine ⟨hgood, typedEmbeddingFamily F G τ A hinj hedge, ?_, ?_⟩
  · rw [card_typedEmbeddingFamily]
    exact hgood
  · exact fun _ hf => typedEmbeddingFamily_fst F G τ A hinj hedge hf

end SingletonTransfer.Regularity.PartiteComplex
