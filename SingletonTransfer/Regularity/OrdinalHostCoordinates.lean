module

public import SingletonTransfer.Regularity.MonochromaticUnaryCapture
public import SingletonTransfer.Regularity.HostSourceTransport

/-!
# Actual unary and source coordinates under a finite index equivalence

Only the host input is put in ordinal coordinates. Raw face partitions and
the constructed child hierarchy need no reindexing. The unary labels are
read at their actual vertices, and transporting a repaired total source
back through the vertex equivalence preserves its exact disagreement count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex

universe u v w z

attribute [local instance] Classical.propDecidable

namespace ComplexPartition

variable {I : Type u} {J : Type w} [Fintype I] [Fintype J]
  {V : I → Type v} {a b : ℕ → ℕ}

/-- Exact unary input labels in any chosen index coordinates. -/
def Labeling.unaryReindex (P : Labeling V 1 a) (e : J → I) :
    Labeling (fun j => V (e j)) 1 a where
  label Y x :=
    ⟨(P.unaryColour (e (unaryIndex Y))
      (x ⟨unaryIndex Y, unaryIndex_mem Y⟩)).val, by
      have hcard : Y.val.card = 1 := by
        have h := (mem_completeFaces 1 Y.val).mp Y.property
        omega
      simpa only [hcard] using
        (P.unaryColour (e (unaryIndex Y))
          (x ⟨unaryIndex Y, unaryIndex_mem Y⟩)).isLt⟩

@[simp] theorem Labeling.unaryColour_unaryReindex
    (P : Labeling V 1 a) (e : J → I) (j : J) (x : V (e j)) :
    (P.unaryReindex e).unaryColour j x = P.unaryColour (e j) x := by
  have hj : unaryIndex (unaryFace j) = j :=
    Finset.mem_singleton.mp (unaryIndex_mem (unaryFace j))
  let j₀ : ({j} : Finset J) :=
    ⟨unaryIndex (unaryFace j), unaryIndex_mem (unaryFace j)⟩
  have hj₀ : j₀ = ⟨j, Finset.mem_singleton_self j⟩ := Subtype.ext hj
  apply Fin.ext
  change (P.unaryColour (e j₀.val)
    (LocalVertices.singletonAssignment (V := fun j => V (e j)) j x j₀)).val = _
  rw [hj₀]
  rfl

/-- Label refinement at rank one factors the actual vertex colours. -/
theorem Labeling.Refines.unaryColour_eq
    {P : Labeling V 1 a} {C : Labeling V 1 b} (hC : C.Refines P)
    (i : I) {x y : V i} (hxy : C.unaryColour i x = C.unaryColour i y) :
    P.unaryColour i x = P.unaryColour i y := by
  apply Fin.ext
  apply congrArg (fun z : Fin (a (unaryFace i).val.card) => z.val)
  apply hC (unaryFace i)
  apply Fin.ext
  exact congrArg (fun z : Fin (b 1) => z.val) hxy

/-- Actual constancy on every child class gives complete unary capture for
any subsequent unary labeling, including every collision-default profile. -/
theorem Labeling.refines_parentPullback_of_unary_constancy
    {W : J → Type v} (P : Labeling V 1 a) (τ : J → I)
    (ι : ∀ j, W j ↪ V (τ j)) (c : J → Fin (a 1))
    (hc : ∀ j x, P.unaryColour (τ j) (ι j x) = c j)
    (Q : Labeling W 1 b) (d : Profile J 1 a) :
    Q.Refines (P.parentPullback τ ι d) := by
  intro Y x y _
  apply Fin.ext
  rw [unary_parentPullback_label_value P τ ι d Y x
    ⟨unaryIndex Y, unaryIndex_mem Y⟩,
    unary_parentPullback_label_value P τ ι d Y y
      ⟨unaryIndex Y, unaryIndex_mem Y⟩, hc, hc]

/-- A chosen ordinal presentation of a finite index type with known order. -/
def ordinalIndexEquiv {m : ℕ} (hI : Fintype.card I = m) : Fin m ≃ I :=
  (Fin.castOrderIso hI.symm).toEquiv.trans (Fintype.equivFin I).symm

end ComplexPartition

namespace ParentBlocks

open ComplexPartition

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a b : ℕ → ℕ} {h : ℕ}

/-- Blocks of a genuine unary refinement carry explicit constant old labels. -/
theorem exists_unary_class_colours_of_refines
    (P₀ : Labeling V 1 a) (C : Labeling V 1 b) (hC : C.Refines P₀)
    (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h) :
    ∃ c : Index P → Fin (a 1), ∀ j x,
      P₀.unaryColour (parent P j) (coordinateEmbedding P j x) = c j := by
  have hne (j : Index P) : Nonempty (VertexClass P j) := by
    apply Fintype.card_pos_iff.mp
    rw [card_vertexClass]
    exact (P j.1).size_pos
  let x₀ : ∀ j, VertexClass P j := fun j => Classical.choice (hne j)
  refine ⟨fun j => P₀.unaryColour (parent P j)
    (coordinateEmbedding P j (x₀ j)), ?_⟩
  intro j x
  apply hC.unaryColour_eq
  exact (coordinate_colour P j x).trans (coordinate_colour P j (x₀ j)).symm

end ParentBlocks

namespace VertexRefinement

variable {X : Type u} {Y : Type v} {C : Type w}
  [DecidableEq X] [DecidableEq Y]

/-- Reindexing a whole-host source and transporting it back gives exactly
the original source, on every unordered vertex set. -/
theorem transportHostSource_equiv_pullback (e : X ≃ Y) (L : Finset Y → C) :
    transportHostSource e.toEmbedding L (fun E => L (E.image e)) = L := by
  funext E
  have hE : (E.image e.symm).image e = E := by
    simp only [Finset.image_image, Function.comp_def, Equiv.apply_symm_apply]
    exact Finset.image_id
  calc
    _ = transportHostSource e.toEmbedding L (fun F => L (F.image e))
        ((E.image e.symm).image e) := congrArg _ hE.symm
    _ = L ((E.image e.symm).image e) :=
      transportHostSource_apply e.toEmbedding L _ _
    _ = L E := congrArg L hE

variable [Fintype X] [Fintype Y]

/-- Changing ordinal host coordinates preserves the true source edit count. -/
theorem card_changedLabels_transportHostSource_equiv
    (e : X ≃ Y) (L : Finset Y → C) (L' : Finset X → C) :
    (changedLabels L (transportHostSource e.toEmbedding L L')).card =
      (changedLabels (fun E => L (E.image e)) L').card := by
  have h := card_changedLabels_transportHostSource e.toEmbedding L
    (fun E => L (E.image e)) L'
  rw [transportHostSource_equiv_pullback] at h
  exact h

end VertexRefinement

end SingletonTransfer.Regularity
