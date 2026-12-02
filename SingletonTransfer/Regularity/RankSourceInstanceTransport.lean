module

public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative
public import SingletonTransfer.Regularity.OriginalHostTripleDensity
public import SingletonTransfer.Regularity.RankHostCleaningBudget

/-!
# Equality-instance transport for actual original-edge source success

Both the finite edge indicator and its actual image source are unchanged
by computational choices of equality on the original host.
-/

@[expose] public section

namespace SingletonTransfer.Regularity.RankHostGeometry

universe u v

/-- Original-edge source success is independent of both equality decisions. -/
theorem sourceSuccess_edgeColour_decidableEq_iff
    {r : ℕ} {Host : Type v}
    (d₁ d₂ d₃ d₄ : DecidableEq Host)
    (S : RankHostGeometry.{u, v} r Host) (G : KGraph (r + 2) Host)
    (q : ℕ) (γ ν : ℝ) :
    (letI := d₁
     S.SourceSuccess (letI := d₂; OriginalHost.edgeColour G) q γ ν) ↔
      (letI := d₃
       S.SourceSuccess (letI := d₄; OriginalHost.edgeColour G) q γ ν) := by
  cases Subsingleton.elim d₁ d₃
  cases Subsingleton.elim d₂ d₄
  rfl

/-- The actual deleted-edge count is independent of the finite equality
algorithms used for the cleaned graph and for the set difference. -/
theorem card_removed_cleanedGraph_decidableEq_eq
    {r : ℕ} {Host : Type v}
    (d₁ d₂ d₃ d₄ : DecidableEq Host)
    (S : RankHostGeometry.{u, v} r Host) [DecidableEq (Sigma S.Vertex)]
    (G : KGraph (r + 2) Host) (q : ℕ) (ε τ : ℝ) :
    (letI := d₁
     (G.edges \ (letI := d₂; S.cleanedGraph G q ε τ).edges).card) =
      (letI := d₃
       (G.edges \ (letI := d₄; S.cleanedGraph G q ε τ).edges).card) := by
  cases Subsingleton.elim d₁ d₃
  cases Subsingleton.elim d₂ d₄
  rfl

end SingletonTransfer.Regularity.RankHostGeometry
