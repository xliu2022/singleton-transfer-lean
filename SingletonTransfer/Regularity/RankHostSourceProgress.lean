module

public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative

/-!
# Actual source progress and retained-host invariants at every rank

A transition records the real captured raw partition, numerical Step on
the fixed original source, genuinely nested retained vertices, and its
uniform strict gain. The invariant allows tests and every rank error to
depend on the full final alphabet and actual number of retained classes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition VertexRefinement

universe u v z

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host] {c : ℕ}

/-- A genuine high branch on the same original host and original source. -/
def SourceProgress (H : Finset Host → Fin c) (ξ ε ν : ℝ)
    (S Q : RankHostGeometry.{u, v} r Host) : Prop :=
  ∃ A : FacePartition (r + 2) S.Index S.Vertex,
    A.CapturesHierarchy S.hierarchy ∧
    FixedHostState.Step (hostEdgeWeight (r + 2)) (S.toState H)
      (FixedHostState.ofPartition (S.rawPartition A) H) (Q.toState H)
      (2 * c * (((r + 2 : ℕ) : ℝ) * ξ +
        ((r + 2).choose 2 : ℝ) / (Fintype.card S.Index : ℝ))) ∧
    (∃ κ : Sigma Q.Vertex ↪ Sigma S.Vertex,
      Q.embedding = κ.trans S.embedding ∧
      ((embeddingDiscard κ).card : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex)) ∧
    (S.toState H).energy (hostEdgeWeight (r + 2)) + rankRepairedGain (r + 2) c ν <
      (Q.toState H).energy (hostEdgeWeight (r + 2))

theorem SourceProgress.energy_le {H : Finset Host → Fin c} {ξ ε ν : ℝ}
    {S Q : RankHostGeometry.{u, v} r Host} (h : SourceProgress H ξ ε ν S Q) :
    (S.toState H).energy (hostEdgeWeight (r + 2)) + rankRepairedGain (r + 2) c ν ≤
      (Q.toState H).energy (hostEdgeWeight (r + 2)) := by
  obtain ⟨A, hA⟩ := h
  exact hA.2.2.2.le

theorem SourceProgress.nested {H : Finset Host → Fin c} {ξ ε ν : ℝ}
    {S Q : RankHostGeometry.{u, v} r Host} (h : SourceProgress H ξ ε ν S Q) :
    ∃ κ : Sigma Q.Vertex ↪ Sigma S.Vertex,
      Q.embedding = κ.trans S.embedding ∧
      ((embeddingDiscard κ).card : ℝ) ≤ ε * Fintype.card (Sigma S.Vertex) := by
  obtain ⟨A, hA⟩ := h
  exact hA.2.2.1

/-- Every stage retains actual geometry and final divisibility, including
when a successful source appears before the scheduled last stage. -/
def SourceIterationInv (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℝ)
    {C : Type z} (f : Host → C) (m₀ d : ℕ) (α ε : ℝ)
    (i : ℕ) (S : RankHostGeometry.{u, v} r Host) : Prop :=
  S.Good (q S.alphabet (Fintype.card S.Index))
      (δ S.alphabet (Fintype.card S.Index)) (1 / 2) ∧
    m₀ ≤ Fintype.card S.Index ∧ S.CapturesRoot f ∧
    S.DiscardBudget (α + (i : ℝ) * ε) ∧ d ∣ S.order

omit [DecidableEq Host] in
theorem SourceIterationInv.discard_half
    {q : (ℕ → ℕ) → ℕ → ℕ} {δ : (ℕ → ℕ) → ℕ → ℕ → ℝ}
    {m₀ d i L : ℕ} {C : Type z} {f : Host → C}
    {α ε : ℝ} {S : RankHostGeometry.{u, v} r Host}
    (h : SourceIterationInv q δ f m₀ d α ε i S)
    (hε : 0 ≤ ε) (hα : α ≤ 1 / 4) (hsum : (L : ℝ) * ε < α) (hi : i ≤ L) :
    S.DiscardBudget (1 / 2) := by
  apply h.2.2.2.1.mono
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε
  linarith only [hi', hsum, hα]

omit [DecidableEq Host] in
theorem SourceIterationInv.discard_total
    {q : (ℕ → ℕ) → ℕ → ℕ} {δ : (ℕ → ℕ) → ℕ → ℕ → ℝ}
    {m₀ d i L : ℕ} {C : Type z} {f : Host → C}
    {α ε ρ : ℝ} {S : RankHostGeometry.{u, v} r Host}
    (h : SourceIterationInv q δ f m₀ d α ε i S)
    (hε : 0 ≤ ε) (hα : α ≤ ρ / 2) (hsum : (L : ℝ) * ε < α) (hi : i ≤ L) :
    S.DiscardBudget ρ := by
  apply h.2.2.2.1.mono
  have hi' := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) hε
  linarith only [hi', hsum, hα]

end SingletonTransfer.Regularity.RankHostGeometry
