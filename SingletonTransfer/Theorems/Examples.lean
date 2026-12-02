module

public import SingletonTransfer.Theorems.DirectCodegree
public import SingletonTransfer.Theorems.SingleEdge
public import SingletonTransfer.Transforms.PsiField

/-! Exact consequences of the direct transfer theorem. -/

@[expose] public section

namespace SingletonTransfer.Direct

open CodegreeDensity

/-- An unconditional family with threshold q/(q+1). -/
theorem singleEdge_family_density (q : ℕ) :
    density (graph singleEdge q) = (q : ℝ) / (q + 1) := by
  rw [density_direct_eq singleEdge q singleEdge_edges_nonempty,
    singleEdge_density, psi_at_zero]

/-- The actual 33-vertex, 38-edge obstruction has threshold one half. -/
theorem singleEdge_first :
    Fintype.card (Vertex (Fin 3) 1) = 33 ∧
    (graph singleEdge 1).edges.card = 38 ∧
    density (graph singleEdge 1) = 1 / 2 := by
  refine ⟨singleEdge_vertices, singleEdge_edges, ?_⟩
  rw [singleEdge_family_density]
  norm_num

theorem f32_edges_nonempty : f32.edges.Nonempty := by simp [f32]

/-- The external F32 density theorem is an explicit premise, not a new axiom. -/
theorem f32_family_density (h32 : density f32 = 1 / 3) (q : ℕ) :
    density (graph f32 q) = (2 * (q : ℝ) + 1) / (2 * (q : ℝ) + 3) := by
  rw [density_direct_eq f32 q f32_edges_nonempty, h32, psi_one_third_general]

/-- The paper's 135/233/3/5 example, with its external baseline stated explicitly. -/
theorem f32_first (h32 : density f32 = 1 / 3) :
    Fintype.card (Vertex (Fin 5) 1) = 135 ∧
    (graph f32 1).edges.card = 233 ∧
    density (graph f32 1) = 3 / 5 := by
  refine ⟨f32_vertices, f32_edges, ?_⟩
  rw [f32_family_density h32]
  norm_num

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- The direct transfer preserves the field generated over Q by the threshold. -/
theorem density_direct_subfield (F : ThreeGraph V) (q : ℕ) (hF : F.edges.Nonempty) :
    Subfield.closure ({density (graph F q)} : Set ℝ) =
      Subfield.closure ({density F} : Set ℝ) := by
  rw [density_direct_eq F q hF]
  exact psi_subfield_closure q (density_le_one hF)

/-- Algebraicity is preserved in both directions. -/
theorem isAlgebraic_density_direct_iff (F : ThreeGraph V) (q : ℕ)
    (hF : F.edges.Nonempty) :
    IsAlgebraic ℚ (density (graph F q)) ↔ IsAlgebraic ℚ (density F) := by
  rw [density_direct_eq F q hF]
  exact isAlgebraic_psi_iff q (density_le_one hF)

end SingletonTransfer.Direct
