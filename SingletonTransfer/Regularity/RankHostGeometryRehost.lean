module

public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative

/-!
# The same successful rank geometry inside another host

Changing only the ambient host preserves every retained class, hierarchy
label and local source edit. The actual discarded vertices satisfy the
usual composition budget. This terminal transport makes no energy claim
about the auxiliary outside partition.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement

universe u v w z

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {X : Type v} {Host : Type w}
  [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host]

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
/-- Keep the actual retained geometry and compose its host embedding. -/
def rehost (S : RankHostGeometry.{u, v} r X) (ι : X ↪ Host) :
    RankHostGeometry.{u, w} r Host where
  Index := S.Index
  Vertex := S.Vertex
  order := S.order
  order_pos := S.order_pos
  index_pos := S.index_pos
  class_card := S.class_card
  alphabet := S.alphabet
  alphabet_pos := S.alphabet_pos
  alphabet_normalized := S.alphabet_normalized
  hierarchy := S.hierarchy
  embedding := S.embedding.trans ι
  Outside := S.Outside
  outside := fun _ => S.outside ∅

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
theorem complexity_rehost (S : RankHostGeometry.{u, v} r X) (ι : X ↪ Host) :
    (S.rehost ι).complexity = S.complexity := rfl

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
/-- Every hierarchy predicate is unchanged by ambient-host composition. -/
theorem Good.rehost {S : RankHostGeometry.{u, v} r X} (ι : X ↪ Host)
    {q : ℕ} {δ : ℕ → ℝ} {σ : ℝ} (h : S.Good q δ σ) :
    (S.rehost ι).Good q δ σ := h

omit [Fintype X] [Fintype Host] [DecidableEq X] [DecidableEq Host] in
theorem CapturesRoot.rehost {S : RankHostGeometry.{u, v} r X} (ι : X ↪ Host)
    {C : Type z} {f : Host → C} (h : S.CapturesRoot (fun x => f (ι x))) :
    (S.rehost ι).CapturesRoot f := h

omit [DecidableEq X] [DecidableEq Host] in
/-- The two actual discarded-vertex budgets add under composition. -/
theorem DiscardBudget.rehost {S : RankHostGeometry.{u, v} r X} (ι : X ↪ Host)
    {ρ σ : ℝ} (hσ : 0 ≤ σ)
    (hfirst : ((embeddingDiscard ι).card : ℝ) ≤ ρ * Fintype.card Host)
    (hsecond : S.DiscardBudget σ) :
    (S.rehost ι).DiscardBudget (ρ + σ) :=
  card_embeddingDiscard_comp_le ι S.embedding hσ hfirst hsecond

omit [Fintype X] [Fintype Host] in
/-- Every retained face reads exactly the same original source value. -/
theorem rankSource_rehost (S : RankHostGeometry.{u, v} r X) (ι : X ↪ Host)
    {c : ℕ} (H : Finset Host → Fin c) :
    (S.rehost ι).rankSource H = S.rankSource (fun E => H (E.image ι)) := by
  funext e x
  change H ((LocalVertices.toEdge x).image (ι ∘ S.embedding)) =
    H (((LocalVertices.toEdge x).image S.embedding).image ι)
  exact congrArg H Finset.image_image.symm

omit [Fintype X] [Fintype Host] in
/-- A successful original-source approximation keeps its exact local edit
budget when the ambient host embedding is composed. -/
theorem SourceSuccess.rehost {S : RankHostGeometry.{u, v} r X} (ι : X ↪ Host)
    {c q : ℕ} {H : Finset Host → Fin c} {γ ν : ℝ}
    (h : S.SourceSuccess (fun E => H (E.image ι)) q γ ν) :
    (S.rehost ι).SourceSuccess H q γ ν := by
  unfold SourceSuccess at h ⊢
  rw [rankSource_rehost]
  exact h

end SingletonTransfer.Regularity.RankHostGeometry
