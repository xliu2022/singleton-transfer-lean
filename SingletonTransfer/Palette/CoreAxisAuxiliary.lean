module

public import SingletonTransfer.Palette.CoreAxisTypes
public import SingletonTransfer.Palette.HigherFaceCompleteTuple
public import SingletonTransfer.Hypergraph.CompleteTupleEmbedding
public import SingletonTransfer.Weighted.AlignedSampling

/-! # Actual root independence and data mass on the auxiliary type product -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s T : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  {κ : Type*} {V : κ → Type*} {R : Type*} [DecidableEq R]
  {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
  {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}

def auxColor (χ : TypeSpace B A → Option R) : (∀ i, A i) → Option R := χ ∘ auxPoint

omit [Nontrivial I] in
theorem Admissible.aux_root_independent [∀ i J, Nonempty (C i J)]
    (hχ : Admissible P F χ) (l : R) :
    (KGraph.pi (fun i => (P i).aux.support)).Independent (RootPartition.fiber (auxColor χ) l) := by
  intro E hE hsub
  have hcoord (i : I) : E.image (fun x => x i) ∈ (P i).aux.support.edges :=
    (KGraph.coordinateHom (fun i => (P i).aux.support) i).map_edge E hE
  choose p hp using fun i => (P i).aux.exists_graphOfProfile_edge (hcoord i)
  have he : E ∈ (KGraph.pi (fun i => (P i).aux.graphOfProfile (p i))).edges :=
    (KGraph.mem_pi_edges_iff _ E).mpr ⟨(KGraph.pi _).uniform E hE, hp⟩
  apply hχ.independent p l (E.image (auxEmbedding P p)) ((auxEmbedding P p).map_edge E he)
  intro x hx
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hx
  exact (RootPartition.mem_fiber (auxColor χ) l v).mp (hsub hv)

omit [Nontrivial I] [DecidableEq R] in
theorem Admissible.aux_data_mass_mul_le [∀ i, Nonempty (A i)]
    (hχ : Admissible P F χ) (a : κ) [Fintype (V a)] [DecidableEq (V a)]
    {ν : ∀ i, (Fin T → A i) → ℝ}
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hsupp : ∀ i t, ν i t ≠ 0 → t ∈ (P i).aux.cliqueTuples T)
    (hmarg : ∀ i j x, (∑ t, if t j = x then ν i t else 0) = uniformWeight (A i) x) :
    (T : ℝ) * mass (piWeight (fun i => uniformWeight (A i))) (RootPartition.data (auxColor χ)) ≤
      (Fintype.card (V a) : ℝ) - 1 := by
  classical
  apply aligned_mass_mul_le_of_count_le hν hmarg
  intro ξ hξ
  have hrow (i : I) : Function.Injective (ξ i) ∧ (P i).aux.IsClique (KGraph.tupleEdge (ξ i)) :=
    ((P i).aux.mem_cliqueTuples (ξ i)).mp (hsupp i (ξ i)
      ((prod_ne_zero_iff.mp hξ) i (mem_univ i)))
  choose p hp using fun i => (P i).aux.exists_completeTuple_of_clique (ξ i) (hrow i).1 (hrow i).2
  let D := alignedPositions (RootPartition.data (auxColor χ)) ξ
  have hcard : D.card < Fintype.card (V a) := by
    by_contra hn
    have hle : Fintype.card (V a) ≤ D.card := Nat.le_of_not_gt hn
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (α := V a) (s := D) hle
    let f (i : I) : KGraph.Embedding (F a) ((P i).aux.graphOfProfile (p i)) :=
      KGraph.Embedding.intoCompleteTuple (F a) _ (ξ i) (hrow i).1 (hp i) e
    let t (v : V a) : TypeSpace B A := auxPoint (alignedPoint ξ (e v))
    have ht : Function.Injective t := by
      intro v w hvw
      have hpoint := auxPoint_injective hvw
      obtain ⟨i⟩ := ‹Nonempty I›
      exact e.injective ((hrow i).1 (congrFun hpoint i))
    let emb : KGraph.Embedding (F a) (profileGraph P p) :=
      embeddingOfProjections (F a) P p t ht
        (fun i => ((P i).auxEmbedding (p i)).toHom.comp (f i).toHom) (fun _ _ => rfl)
    obtain ⟨v, hv⟩ := hχ.data_free p a emb
    have hvD : e v ∈ D := he ⟨v, rfl⟩
    have hc := (RootPartition.mem_data (auxColor χ) (alignedPoint ξ (e v))).mp
      (mem_alignedPositions.mp hvD)
    exact hv hc
  have hcR : (D.card : ℝ) + 1 ≤ Fintype.card (V a) := by exact_mod_cast Nat.succ_le_of_lt hcard
  linarith only [hcR]

end SingletonTransfer.CoreAxis
