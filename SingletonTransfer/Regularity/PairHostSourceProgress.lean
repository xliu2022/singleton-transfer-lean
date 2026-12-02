module

public import SingletonTransfer.Regularity.PairHostGeometryRepair
public import SingletonTransfer.Regularity.RankThreeSourceSuccess
public import SingletonTransfer.Regularity.RankThreeIterationBudget

/-!
# Actual fixed-source progress between geometric pair states

A transition records the raw refinement, its actual numerical Step, the
real nested vertex embedding with its local discarded count, and the
strict original-host energy gain.  Successful states contain an actual
regular source, not an assumed small gap.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement WeightedKernel FacePartition

universe u v z

attribute [local instance] Classical.propDecidable

variable {Host : Type v} [Fintype Host] [DecidableEq Host] {c : ℕ}

/-- Read the same original H on the actual retained crossing triples. -/
def tripleSource (S : PairHostGeometry.{u, v} Host) (H : Finset Host → Fin c) :=
  hostFaceSource (fun E => H (E.image S.embedding)) (k := 3)

/-- The terminal predicate contains a genuinely constructed regular source. -/
def SourceSuccess (S : PairHostGeometry.{u, v} Host) (H : Finset Host → Fin c)
    (q : ℕ) (γ ν : ℝ) : Prop :=
  RankThreeSourceSuccess S.hierarchy (S.tripleSource H) q γ ν S.order

/-- A real high-branch transition, including actual nesting and edit data. -/
def SourceProgress (H : Finset Host → Fin c) (ξ ε ν : ℝ)
    (S Q : PairHostGeometry.{u, v} Host) : Prop :=
  ∃ A : FacePartition 3 S.Index S.Vertex,
    A.CapturesHierarchy S.hierarchy ∧
    FixedHostState.Step (hostEdgeWeight 3) (S.toState H)
      (FixedHostState.ofPartition (S.rawPartition A) H) (Q.toState H)
      (6 * c * ξ + 12 * c / (Fintype.card S.Index : ℝ)) ∧
    (∃ κ : Sigma Q.Vertex ↪ Sigma S.Vertex,
      Q.embedding = κ.trans S.embedding ∧
      ((embeddingDiscard κ).card : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex)) ∧
    (S.toState H).energy (hostEdgeWeight 3) +
        (ν / ((c : ℝ) + 1)) ^ 2 / 72 <
      (Q.toState H).energy (hostEdgeWeight 3)

/-- The gain used by stopping belongs to the actual recorded transition. -/
theorem SourceProgress.energy_le {H : Finset Host → Fin c} {ξ ε ν : ℝ}
    {S Q : PairHostGeometry.{u, v} Host} (h : SourceProgress H ξ ε ν S Q) :
    (S.toState H).energy (hostEdgeWeight 3) +
        (ν / ((c : ℝ) + 1)) ^ 2 / 72 ≤
      (Q.toState H).energy (hostEdgeWeight 3) := by
  obtain ⟨A, hA⟩ := h
  exact hA.2.2.2.le

/-- Every progress step carries a true embedding of retained vertices. -/
theorem SourceProgress.nested {H : Finset Host → Fin c} {ξ ε ν : ℝ}
    {S Q : PairHostGeometry.{u, v} Host} (h : SourceProgress H ξ ε ν S Q) :
    ∃ κ : Sigma Q.Vertex ↪ Sigma S.Vertex,
      Q.embedding = κ.trans S.embedding ∧
      ((embeddingDiscard κ).card : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex) := by
  obtain ⟨A, hA⟩ := h
  exact hA.2.2.1

/-- The geometric invariant also retains final divisibility at an early
successful stop, rather than only at the terminal depth of a high run. -/
def SourceIterationInv (q : ℕ) (η : ℕ → ℕ → ℝ) {C : Type z} (f : Host → C)
    (m₀ d : ℕ) (α ε : ℝ) (i : ℕ) (S : PairHostGeometry.{u, v} Host) : Prop :=
  S.Good q (η S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
    m₀ ≤ Fintype.card S.Index ∧ S.CapturesRoot f ∧
    S.DiscardBudget (α + (i : ℝ) * ε) ∧ d ∣ S.order

omit [DecidableEq Host] in
/-- The entire scheduled run stays within the half-retention region used
to choose its single fixed positive host gain. -/
theorem SourceIterationInv.discard_half
    {q m₀ d i L : ℕ} {η : ℕ → ℕ → ℝ} {C : Type z} {f : Host → C}
    {α ε : ℝ} {S : PairHostGeometry.{u, v} Host}
    (h : SourceIterationInv q η f m₀ d α ε i S)
    (hε : 0 ≤ ε) (hα : α ≤ 1 / 4) (hsum : (L : ℝ) * ε < α) (hi : i ≤ L) :
    S.DiscardBudget (1 / 2) := by
  apply h.2.2.2.1.mono
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε
  linarith only [hi', hsum, hα]

omit [DecidableEq Host] in
/-- Choosing alpha at most half the requested total budget pays every
actual discarded vertex at any early or final stage of the run. -/
theorem SourceIterationInv.discard_total
    {q m₀ d i L : ℕ} {η : ℕ → ℕ → ℝ} {C : Type z} {f : Host → C}
    {α ε ρ : ℝ} {S : PairHostGeometry.{u, v} Host}
    (h : SourceIterationInv q η f m₀ d α ε i S)
    (hε : 0 ≤ ε) (hα : α ≤ ρ / 2) (hsum : (L : ℝ) * ε < α) (hi : i ≤ L) :
    S.DiscardBudget ρ := by
  apply h.2.2.2.1.mono
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε
  linarith only [hi', hsum, hα]

end SingletonTransfer.Regularity.PairHostGeometry
