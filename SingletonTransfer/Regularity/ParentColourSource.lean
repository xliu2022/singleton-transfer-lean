module

public import SingletonTransfer.Regularity.ParentFaceAssignments
public import SingletonTransfer.Regularity.TypeMapTests

/-!
# A total source colour family on actual child classes

The old source is read through the actual coordinate embeddings on every
parent-crossing face. Faces with repeated parent types receive one explicit
default colour. No injectivity of the parent map on the whole child index
set is required. The same total family can therefore be used in both the
regularity construction and its actual assignment edit count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open LocalVertices

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type v} [DecidableEq I]
  {V : I → Type w} {W : J → Type z} {C : Type t} {k : ℕ}

/-- Pull an old colour family to crossing child faces and prescribe one
constant colour on every parent-collision face. -/
def parentColourPullback (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (e : Face k J) (x : LocalVertices W e.val) : C :=
  if hX : Set.InjOn τ (↑e.val : Set J) then
    g (imageFace τ e hX) (parentEmbedding τ ι e.val hX x)
  else c₀

/-- On an actual crossing face the new source reads the old colour of
the actual embedded assignment. -/
theorem parentColourPullback_crossing (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (e : Face k J) (hX : Set.InjOn τ (↑e.val : Set J))
    (x : LocalVertices W e.val) :
    parentColourPullback τ ι g c₀ e x =
      g (imageFace τ e hX) (parentEmbedding τ ι e.val hX x) := by
  simp only [parentColourPullback, hX, ↓reduceDIte]

/-- On every collision face the source is the prescribed constant. -/
theorem parentColourPullback_collision (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (g : ∀ e : Face k I, LocalVertices V e.val → C) (c₀ : C)
    (e : Face k J) (hX : ¬ Set.InjOn τ (↑e.val : Set J))
    (x : LocalVertices W e.val) :
    parentColourPullback τ ι g c₀ e x = c₀ := by
  simp only [parentColourPullback, hX, ↓reduceDIte]

end SingletonTransfer.Regularity.FacePartition
