module

public import SingletonTransfer.Regularity.HostSourceExtension

/-!
# Transport of actual source repairs into a fixed larger host

The same outside source is used for both extensions. Thus edits are exactly
the image of the actual smaller-host edits, and their factorial-normalized
mass only decreases when measured with the larger original host order.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

universe u v w

attribute [local instance] Classical.propDecidable

variable {X : Type u} {V : Type v} {C : Type w} [DecidableEq V]

/-- Extend an entire actual set-colouring through a vertex embedding,
retaining a fixed outside source. -/
def transportHostSource (ι : X ↪ V) (outside : Finset V → C)
    (L : Finset X → C) : Finset V → C :=
  Function.extend (Finset.image ι) L outside

/-- Every actual embedded unordered vertex set reads the original source. -/
@[simp] theorem transportHostSource_apply
    (ι : X ↪ V) (outside : Finset V → C) (L : Finset X → C) (E : Finset X) :
    transportHostSource ι outside L (E.image ι) = L E :=
  (Finset.image_injective ι.injective).extend_apply _ _ E

variable [Fintype X] [Fintype V]

/-- There is no outside contribution or multiplicity in the actual edits. -/
theorem changedLabels_transportHostSource
    (ι : X ↪ V) (outside : Finset V → C) (L L' : Finset X → C) :
    changedLabels (transportHostSource ι outside L) (transportHostSource ι outside L') =
      (changedLabels L L').image (Finset.image ι) :=
  changedLabels_two_extensions_eq_image (Finset.image ι)
    (Finset.image_injective ι.injective) outside L L'

theorem card_changedLabels_transportHostSource
    (ι : X ↪ V) (outside : Finset V → C) (L L' : Finset X → C) :
    (changedLabels (transportHostSource ι outside L) (transportHostSource ι outside L')).card =
      (changedLabels L L').card :=
  card_changedLabels_two_extensions (Finset.image ι)
    (Finset.image_injective ι.injective) outside L L'

/-- A retained-domain edit budget remains valid in the fixed original host. -/
theorem normalized_transportHostSource_edits_le
    (ι : X ↪ V) (outside : Finset V → C) (L L' : Finset X → C)
    (hX : 0 < Fintype.card X) (k : ℕ) :
    (k.factorial : ℝ) *
        (changedLabels (transportHostSource ι outside L) (transportHostSource ι outside L')).card /
        (Fintype.card V : ℝ) ^ k ≤
      (k.factorial : ℝ) * (changedLabels L L').card / (Fintype.card X : ℝ) ^ k := by
  rw [card_changedLabels_transportHostSource]
  have hcard : (Fintype.card X : ℝ) ≤ Fintype.card V :=
    Nat.cast_le.mpr (Fintype.card_le_of_injective ι ι.injective)
  exact div_le_div_of_nonneg_left (by positivity) (pow_pos (Nat.cast_pos.mpr hX) k)
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard k)

end SingletonTransfer.Regularity.VertexRefinement
