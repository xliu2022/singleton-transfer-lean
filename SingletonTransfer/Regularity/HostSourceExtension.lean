module

public import SingletonTransfer.Regularity.InjectiveSourceExtension
public import SingletonTransfer.Regularity.ParentHostSourceEdits

/-!
# Extending actual child sources to the original host

Every child-crossing assignment represents one unordered vertex set. An
actual joint vertex embedding keeps these representations distinct even
when parent types collide. Extending the child source retains the original
host everywhere else, including discarded vertices and same-child sets.
Its full-domain edit count is exactly the sum of the child-face edit counts.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open PartiteComplex FacePartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {J : Type u} {W : J → Type v} {A : Type w} {C : Type z} {k : ℕ}
  [DecidableEq A]

/-- The actual unordered host edge represented by one child assignment. -/
def embeddedAssignmentEdge (ι : Sigma W ↪ A)
    (x : Σ e : Face k J, LocalVertices W e.val) : Finset A :=
  (LocalVertices.toEdge x.2).image ι

/-- Every represented host set has the exact requested rank. -/
theorem card_embeddedAssignmentEdge (ι : Sigma W ↪ A)
    (x : Σ e : Face k J, LocalVertices W e.val) :
    (embeddedAssignmentEdge ι x).card = k := by
  rw [embeddedAssignmentEdge, Finset.card_image_of_injective _ ι.injective,
    LocalVertices.card_toEdge, x.1.property]

/-- Different child faces and assignments remain different actual host sets. -/
theorem embeddedAssignmentEdge_injective (ι : Sigma W ↪ A) :
    Function.Injective (embeddedAssignmentEdge (k := k) ι) := by
  rintro ⟨X, x⟩ ⟨Y, y⟩ hxy
  have he : LocalVertices.toEdge x = LocalVertices.toEdge y :=
    Finset.image_injective ι.injective hxy
  have hXY : X = Y := by
    apply Subtype.ext
    have hs := congrArg clusterSupport he
    simpa only [LocalVertices.support_toEdge] using hs
  subst Y
  have hx : x = y := LocalVertices.toEdge_injective he
  subst y
  rfl

/-- Extend the actual child source and retain the original host off its domain. -/
def liftFaceSource (H : Finset A → C) (ι : Sigma W ↪ A)
    (f : ∀ e : Face k J, LocalVertices W e.val → C) : Finset A → C :=
  Function.extend (embeddedAssignmentEdge ι) (fun x => f x.1 x.2) H

/-- The extended source reads exactly the requested child colour. -/
theorem liftFaceSource_apply (H : Finset A → C) (ι : Sigma W ↪ A)
    (f : ∀ e : Face k J, LocalVertices W e.val → C)
    (e : Face k J) (x : LocalVertices W e.val) :
    liftFaceSource H ι f ((LocalVertices.toEdge x).image ι) = f e x :=
  (embeddedAssignmentEdge_injective ι).extend_apply _ _ ⟨e, x⟩

/-- Discarded-vertex and same-child sets retain their actual original colour. -/
theorem liftFaceSource_eq_of_no_assignment (H : Finset A → C) (ι : Sigma W ↪ A)
    (f : ∀ e : Face k J, LocalVertices W e.val → C) (E : Finset A)
    (hE : ¬ ∃ x : Σ e : Face k J, LocalVertices W e.val,
      embeddedAssignmentEdge ι x = E) : liftFaceSource H ι f E = H E :=
  Function.extend_apply' _ _ E hE

variable [Fintype J] [∀ j, Fintype (W j)] [Fintype A]

/-- The sigma-domain count is exactly the sum over actual child faces. -/
theorem card_changedLabels_sigma_source
    (f g : ∀ e : Face k J, LocalVertices W e.val → C) :
    (changedLabels (fun x : Σ e : Face k J, LocalVertices W e.val => f x.1 x.2)
      (fun x => g x.1 x.2)).card = colourEditCount f g := by
  simp only [changedLabels, colourEditCount, Finset.card_eq_sum_ones,
    Finset.sum_filter, Fintype.sum_sigma]

/-- All edited host sets are precisely the images of edited child assignments. -/
theorem changedLabels_liftFaceSource_eq_image (H : Finset A → C) (ι : Sigma W ↪ A)
    (f : ∀ e : Face k J, LocalVertices W e.val → C) :
    changedLabels H (liftFaceSource H ι f) =
      (changedLabels
        (fun x : Σ e : Face k J, LocalVertices W e.val =>
          H ((LocalVertices.toEdge x.2).image ι))
        (fun x => f x.1 x.2)).image (embeddedAssignmentEdge ι) :=
  changedLabels_extend_eq_image _ (embeddedAssignmentEdge_injective ι) H _

/-- Full original-host edits equal actual child-crossing edits, with no
extra charge for preserved discarded-vertex or same-child sets. -/
theorem card_changedLabels_liftFaceSource (H : Finset A → C) (ι : Sigma W ↪ A)
    (f : ∀ e : Face k J, LocalVertices W e.val → C) :
    (changedLabels H (liftFaceSource H ι f)).card =
      colourEditCount (hostFaceSource (fun E => H (E.image ι))) f := by
  rw [liftFaceSource, card_changedLabels_extend _ (embeddedAssignmentEdge_injective ι)]
  exact card_changedLabels_sigma_source (hostFaceSource (fun E => H (E.image ι))) f

/-- Subsequent child-source repairs also have exact edit counts on the
same original host domain when their outside source is shared. -/
theorem card_changedLabels_liftFaceSources (H : Finset A → C) (ι : Sigma W ↪ A)
    (f g : ∀ e : Face k J, LocalVertices W e.val → C) :
    (changedLabels (liftFaceSource H ι f) (liftFaceSource H ι g)).card =
      colourEditCount f g := by
  rw [liftFaceSource, liftFaceSource,
    card_changedLabels_two_extensions _ (embeddedAssignmentEdge_injective ι)]
  exact card_changedLabels_sigma_source f g

end SingletonTransfer.Regularity.VertexRefinement
