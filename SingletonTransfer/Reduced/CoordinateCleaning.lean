module

public import SingletonTransfer.Palette.FiniteCoordinateCleaning
public import SingletonTransfer.Reduced.CoordinateDensity

/-!
# Actual forbidden-free reduced graphs after coordinate cleaning

A single retained color set is used in every face class. The new reduced
graph projects through its inclusion to the original graph, and therefore
preserves every forbidden-family exclusion.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling

universe u v w
variable {I : Type u} [Fintype I] [LinearOrder I] {M : ℕ}
  {ι : Type v} {A : ι → Type w}

attribute [local instance] Classical.propDecidable

theorem exists_coordinate_cleaning (C : Face 3 I → Palette 3 (Fin M))
    (hM : 0 < M) (F : ∀ i, KGraph 3 (A i))
    (hfree : FreeFamily F (ofConstituents C hM)) {D α ρ : ℝ}
    (hbad : ∀ e i, ((Finset.univ.filter fun a =>
      Palette.conditionalDegree (C e) (uniformWeight (Fin M)) i a < D).card : ℝ) ≤ α * M)
    (hρ : 3 * ((Fintype.card I).choose 3 : ℝ) * α ≤ ρ) (hρone : ρ < 1) :
    ∃ R : ReducedGraph 3 I, R.CoordinateDense (D - 3 * ρ) ∧ FreeFamily F R := by
  obtain ⟨s, hs, σ, _, hdegree⟩ := Palette.exists_common_coordinate_cleaning C hM hbad
    (by simpa only [Face.card] using hρ) hρone
  let R := ofConstituents (fun e => (C e).clone σ) hs
  have hd : R.CoordinateDense (D - 3 * ρ) :=
    (ofConstituents_coordinateDense_iff _ hs _).mpr hdegree
  refine ⟨R, hd, ?_⟩
  rintro j ⟨g⟩
  apply hfree j
  refine ⟨{
    vertexMap := g.vertexMap
    faceColours := fun X => σ (g.faceColours X)
    map_edge := ?_ }⟩
  intro e he
  exact Palette.mem_clone.mp (g.map_edge e he)

end SingletonTransfer.ReducedGraph
