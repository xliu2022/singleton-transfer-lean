module

public import SingletonTransfer.Regularity.ParentSourceEditCounts
public import SingletonTransfer.Regularity.HierarchyColourEnergy

/-!
# One actual host source before and after vertex refinement

A colouring of the actual host vertex sets supplies both the old face
source and the retained child source. Their crossing compatibility follows
from the genuine joint vertex embedding; it is not a separate hypothesis.
The actual edit transport therefore also bounds source energy changes on
any one hierarchy on the retained child classes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w z t

attribute [local instance] Classical.propDecidable

namespace FacePartition

variable {I : Type u} {V : I → Type v} {C : Type t} {k : ℕ}

/-- Read an actual host set-colouring on each unordered crossing assignment. -/
def hostFaceSource (H : Finset (Sigma V) → C)
    (e : Face k I) (x : LocalVertices V e.val) : C := H (LocalVertices.toEdge x)

variable {J : Type w} [DecidableEq I] {W : J → Type z}

/-- The same host source read on actual embedded child vertices agrees
exactly with its old face source on every parent-crossing face. -/
theorem hostFaceSource_parentEmbedding (H : Finset (Sigma V) → C)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (e : Face k J) (he : VertexRefinement.ParentCrossing τ e.val)
    (x : LocalVertices W e.val) :
    hostFaceSource (fun E => H (E.image (VertexRefinement.vertexMap τ ι))) e x =
      hostFaceSource H (imageFace τ e he) (LocalVertices.parentEmbedding τ ι e.val he x) := by
  exact congrArg H (LocalVertices.toEdge_parentEmbedding τ ι e.val he x).symm

variable [Fintype I] [Fintype J] [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

/-- The actual retained host is approximated by the constructed child
source with only the old actual edit count and parent-collision volume. -/
theorem colourEditCount_host_parentColourPullback_le
    (H : Finset (Sigma V) → C) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (VertexRefinement.vertexMap τ ι))
    (g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C) :
    colourEditCount (hostFaceSource (fun E => H (E.image (VertexRefinement.vertexMap τ ι))))
        (parentColourPullback τ ι g c₀) ≤
      colourEditCount (hostFaceSource H) g +
        VertexRefinement.parentCollisionAssignmentMass (W := W) τ k :=
  colourEditCount_parentColourPullback_le_of_crossing τ ι hι (hostFaceSource H) g c₀ _
    (hostFaceSource_parentEmbedding H τ ι)

/-- The same actual host comparison in the constituent normalization used
by the hierarchy energy. The denominator is the actual common child volume. -/
theorem colourEditMass_host_parentColourPullback_le
    (H : Finset (Sigma V) → C) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (VertexRefinement.vertexMap τ ι)) (m : ℕ)
    (hW : ∀ j, Fintype.card (W j) = m)
    (g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C) :
    colourEditMass (hostFaceSource (fun E => H (E.image (VertexRefinement.vertexMap τ ι))))
        (parentColourPullback τ ι g c₀) ≤
      ((colourEditCount (hostFaceSource H) g : ℝ) +
        VertexRefinement.parentCollisionAssignmentMass (W := W) τ k) / (m : ℝ) ^ k :=
  colourEditMass_parentColourPullback_le_of_crossing τ ι hι m hW (hostFaceSource H) g c₀ _
    (hostFaceSource_parentEmbedding H τ ι)

end FacePartition

namespace ComplexPartition

open FacePartition VertexRefinement

variable {I : Type u} {J : Type w} [Fintype I] [Fintype J] [DecidableEq I]
  {V : I → Type v} {W : J → Type z}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] {s k c : ℕ} {a : ℕ → ℕ}

/-- On one actual retained hierarchy the original host and the new source
have close energy, with no colour-count factor in the source edit charge.
This does not compare hierarchy energies on different vertex domains. -/
theorem abs_hierarchyColourEnergy_host_parentSource_sub_le
    (Q : Labeling W s a) (H : Finset (Sigma V) → Fin c)
    (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (m : ℕ)
    (hW : ∀ j, Fintype.card (W j) = m)
    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c) (c₀ : Fin c) :
    |hierarchyColourEnergy (k := k) Q (hostFaceSource (fun E => H (E.image (vertexMap τ ι)))) -
        hierarchyColourEnergy Q (parentColourPullback τ ι g c₀)| ≤
      4 * (((colourEditCount (hostFaceSource H) g : ℝ) +
        parentCollisionAssignmentMass (W := W) τ k) / (m : ℝ) ^ k) := by
  exact (abs_hierarchyColourEnergy_source_sub_le Q _ _).trans
    (mul_le_mul_of_nonneg_left
      (colourEditMass_host_parentColourPullback_le H τ ι hι m hW g c₀) (by norm_num))

end ComplexPartition

end SingletonTransfer.Regularity
