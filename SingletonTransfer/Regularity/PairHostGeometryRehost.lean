module

public import SingletonTransfer.Regularity.PairHostRankThreeExtension
public import SingletonTransfer.Regularity.HostSourceTransport

/-!
# Actual hierarchies transported into a larger original host

Rehosting keeps every retained class and every hierarchy label. The decoded
source is extended by the original source away from the smaller host. Its
true edge edit mass can only decrease, and the two actual vertex losses add.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open ComplexPartition VertexRefinement FacePartition WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

namespace VertexRefinement

variable {X : Type v} {Host : Type w} {C : Type z} [DecidableEq Host]

/-- Pulling back a total source and extending it with that same source
recovers its value on every set, including sets outside the embedding. -/
theorem transportHostSource_embedding_pullback (ι : X ↪ Host)
    (H : Finset Host → C) :
    transportHostSource ι H (fun E => H (E.image ι)) = H := by
  funext E
  by_cases hE : ∃ F : Finset X, F.image ι = E
  · obtain ⟨F, rfl⟩ := hE
    exact transportHostSource_apply ι H _ F
  · exact Function.extend_apply' _ _ _ hE

variable [Fintype X] [Fintype Host]

/-- The exact unordered-edge weight decreases under an actual host embedding. -/
theorem hostEdgeWeight_image_le (ι : X ↪ Host) (hX : 0 < Fintype.card X)
    (k : ℕ) (E : Finset X) :
    hostEdgeWeight k (E.image ι) ≤ hostEdgeWeight k E := by
  have hcard : (Fintype.card X : ℝ) ≤ Fintype.card Host :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective ι ι.injective)
  simp only [hostEdgeWeight, Finset.card_image_of_injective _ ι.injective]
  split_ifs
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (pow_pos (Nat.cast_pos.mpr hX) k)
      (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k)
  · exact le_rfl

/-- Extending the same repaired source gives its true original-host edit
budget, without charging sets of irrelevant ranks. -/
theorem mass_changedLabels_transportHostSource_le
    (ι : X ↪ Host) (hX : 0 < Fintype.card X) (k : ℕ)
    (H : Finset Host → C) (H' : Finset X → C) :
    mass (hostEdgeWeight k) (changedLabels H (transportHostSource ι H H')) ≤
      mass (hostEdgeWeight k) (changedLabels (fun E => H (E.image ι)) H') := by
  have heq := changedLabels_transportHostSource ι H (fun E => H (E.image ι)) H'
  rw [transportHostSource_embedding_pullback] at heq
  rw [heq]
  unfold mass
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective ι.injective h)]
  exact Finset.sum_le_sum fun E _ => hostEdgeWeight_image_le ι hX k E

end VertexRefinement

namespace PairHostGeometry

variable {X : Type v} {Host : Type w} [Fintype X] [Fintype Host]
  [DecidableEq X] [DecidableEq Host]

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
/-- Keep the actual class system and hierarchy inside a larger original host. -/
def rehost (S : PairHostGeometry.{u, v} X) (ι : X ↪ Host) :
    PairHostGeometry.{u, w} Host where
  Index := S.Index
  Vertex := S.Vertex
  order := S.order
  order_pos := S.order_pos
  index_pos := S.index_pos
  class_card := S.class_card
  alphabet := S.alphabet
  alphabet_pos := S.alphabet_pos
  hierarchy := S.hierarchy
  embedding := S.embedding.trans ι
  Outside := S.Outside
  outside := fun _ => S.outside ∅

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
theorem complexity_rehost (S : PairHostGeometry.{u, v} X) (ι : X ↪ Host) :
    (S.rehost ι).complexity = S.complexity := rfl

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
/-- Constancy of an original root label is preserved by composition. -/
theorem CapturesRoot.rehost {S : PairHostGeometry.{u, v} X} (ι : X ↪ Host)
    {f : Host → C} (h : S.CapturesRoot (fun x => f (ι x))) :
    (S.rehost ι).CapturesRoot f := h

omit [DecidableEq X] [DecidableEq Host] in
/-- Rehosting pays exactly the two real discarded-vertex budgets. -/
theorem DiscardBudget.rehost {S : PairHostGeometry.{u, v} X} (ι : X ↪ Host)
    {ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card Host)
    (hsecond : S.DiscardBudget σ) :
    (S.rehost ι).DiscardBudget (ρ + σ) :=
  card_embeddingDiscard_comp_le ι S.embedding hσ hfirst hsecond

/-- The same complete rank-three hierarchy and decoder work in the
original host. The actual source edits retain their full original measure. -/
theorem RankThreeApproximation.rehost
    {S : PairHostGeometry.{u, v} X} (ι : X ↪ Host)
    {c M₃ q : ℕ} {H : Finset Host → Fin c} {η γ σ ν : ℝ}
    (h : S.RankThreeApproximation (fun E => H (E.image ι)) M₃ q η γ σ ν) :
    (S.rehost ι).RankThreeApproximation H M₃ q η γ σ ν := by
  obtain ⟨R, decode, H', htrunc, hreg, heq, happ, hbalance, hfull,
    hdecode, hout, hedit⟩ := h
  unfold RankThreeApproximation
  refine ⟨R, decode, transportHostSource ι H H', htrunc, hreg, heq, happ,
    hbalance, hfull, ?_, ?_, ?_⟩
  · intro e x
    change transportHostSource ι H H'
      ((LocalVertices.toEdge x).image (S.embedding.trans ι)) = _
    have himage : (LocalVertices.toEdge x).image (S.embedding.trans ι) =
        ((LocalVertices.toEdge x).image S.embedding).image ι := by
      change (LocalVertices.toEdge x).image (ι ∘ S.embedding) = _
      exact Finset.image_image.symm
    rw [himage, transportHostSource_apply]
    exact hdecode e x
  · intro E hE
    by_cases hpre : ∃ F : Finset X, F.image ι = E
    · obtain ⟨F, rfl⟩ := hpre
      rw [transportHostSource_apply]
      apply hout F
      rintro ⟨x, hx⟩
      apply hE
      refine ⟨x, ?_⟩
      change (LocalVertices.toEdge x.2).image (ι ∘ S.embedding) = F.image ι
      rw [← Finset.image_image]
      exact congrArg (Finset.image ι) hx
    · exact Function.extend_apply' _ _ _ hpre
  · exact (mass_changedLabels_transportHostSource_le ι S.host_card_pos 3 H H').trans hedit

end PairHostGeometry

end SingletonTransfer.Regularity
