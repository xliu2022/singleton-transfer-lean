module

public import SingletonTransfer.Constructions.CloneLinearConstraints
public import SingletonTransfer.Hypergraph.Faces

/-! # The literal finite family of clone constraints as uniform faces -/

@[expose] public section

namespace SingletonTransfer.KGraph

open Finset

universe u v

variable {s k M : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [DecidableEq W]

def cloneConstraintFaces (R : KGraph s W) : Finset (Face s (V × W)) :=
  (cloneConstraints (V := V) R).edges.attach.image
    (fun E => (⟨E.val, (cloneConstraints R).uniform E.val E.property⟩ : Face s (V × W)))

theorem mem_cloneConstraintFaces (R : KGraph s W) (Y : Face s (V × W)) :
    Y ∈ cloneConstraintFaces R ↔ Y.val ∈ (cloneConstraints R).edges := by
  constructor
  · intro hY
    obtain ⟨E, _, he⟩ := mem_image.mp hY
    exact (congrArg Subtype.val he) ▸ E.property
  · intro hY
    exact mem_image.mpr ⟨⟨Y.val, hY⟩, mem_attach _ _, Subtype.ext rfl⟩

theorem cloneFace_mem_cloneConstraintFaces (R : KGraph s W) (v : V)
    (E : Face s W) (hE : E.val ∈ R.edges) :
    Face.map (cloneClass v) E ∈ cloneConstraintFaces R := by
  apply (mem_cloneConstraintFaces R _).mpr
  apply (mem_cloneConstraints R _).mpr
  exact ⟨v, E.val, hE, by simp only [Face.map_val, map_eq_image]⟩

theorem cloneConstraintFaces_linear (R : KGraph s W)
    (hR : ∀ E ∈ R.edges, ∀ S ∈ R.edges, E ≠ S → (E ∩ S).card ≤ 1) :
    ∀ Y ∈ cloneConstraintFaces (V := V) R,
      ∀ Z ∈ cloneConstraintFaces (V := V) R, Y ≠ Z → (Y.val ∩ Z.val).card ≤ 1 := by
  intro Y hY Z hZ hne
  exact cloneConstraints_linear R hR Y.val Z.val
    ((mem_cloneConstraintFaces R _).mp hY) ((mem_cloneConstraintFaces R _).mp hZ)
    (fun he => hne (Subtype.ext he))

theorem blowup_edge_meets_cloneConstraintFaces (G : KGraph k V)
    (R : KGraph s (Fin M)) :
    ∀ e ∈ (G.blowup M).edges, ∀ Y ∈ cloneConstraintFaces (V := V) R,
      (e ∩ Y.val).card ≤ 1 := by
  intro e he Y hY
  exact blowup_edge_meets_clone_constraint G R e Y.val he
    ((mem_cloneConstraintFaces R _).mp hY)

end SingletonTransfer.KGraph
