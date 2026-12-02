module

public import SingletonTransfer.Regularity.HostCofacePartitionEnergy
public import SingletonTransfer.Regularity.HostFaceProfileEdits
public import SingletonTransfer.Regularity.HostSourceTransport

/-!
# Actual source edit mass under cofaces and host transport

Only sets of the source rank carry weight. Thus arbitrary changes on other
set sizes never enter a coface error estimate. Transport to a larger fixed
host preserves actual sets and can only decrease their normalized mass.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V] {C : Type v}

omit [DecidableEq V] in
/-- The edit graph selects exactly the positive-rank contribution to the
actual full-source edit mass. -/
theorem mass_host_sourceEditGraph (k : ℕ) (L L' : Finset V → C) :
    mass (hostEdgeWeight k) (sourceEditGraph k L L').edges =
      mass (hostEdgeWeight k) (changedLabels L L') := by
  apply Finset.sum_subset
  · intro E hE
    exact (mem_changedLabels _ _ _).mpr ((mem_sourceEditGraph k L L' E).mp hE).2
  · intro E hE hnot
    have hcard : E.card ≠ k := by
      intro he
      exact hnot ((mem_sourceEditGraph k L L' E).mpr
        ⟨he, (mem_changedLabels _ _ _).mp hE⟩)
    simp only [hostEdgeWeight, hcard, ite_false]

/-- Actual lower-rank edited mass incurs exactly the rank coface factor. -/
theorem mass_host_coface_source_edit_mass_le {k : ℕ}
    (L L' : Finset V → C) (hk : 0 < k) (hN : 0 < Fintype.card V) :
    mass (hostEdgeWeight k) (cofaceClosure (sourceEditGraph (k - 1) L L') hk).edges ≤
      (k : ℝ) * mass (hostEdgeWeight (k - 1)) (changedLabels L L') := by
  simpa only [mass_host_sourceEditGraph] using
    mass_host_cofaceClosure_le (sourceEditGraph (k - 1) L L') hk hN

variable {X : Type w} [Fintype X]

/-- The actual image of any finite set of vertex sets has no larger mass
when measured with the original larger host denominator. -/
theorem mass_host_image_le (ι : X ↪ V) (hX : 0 < Fintype.card X)
    (k : ℕ) (E : Finset (Finset X)) :
    mass (hostEdgeWeight k) (E.image (Finset.image ι)) ≤
      mass (hostEdgeWeight k) E := by
  unfold mass
  rw [Finset.sum_image (fun _ _ _ _ h => Finset.image_injective ι.injective h)]
  apply Finset.sum_le_sum
  intro F _hF
  simp only [hostEdgeWeight, Finset.card_image_of_injective F ι.injective]
  split
  · exact div_le_div_of_nonneg_left (Nat.cast_nonneg _)
      (pow_pos (Nat.cast_pos.mpr hX) k)
      (pow_le_pow_left₀ (Nat.cast_nonneg _)
        (Nat.cast_le.mpr (Fintype.card_le_of_injective ι ι.injective)) k)
  · exact le_rfl

/-- Transport through one actual embedding preserves a full source edit
budget without any alphabet or class-count factor. -/
theorem mass_host_transportHostSource_edits_le
    (ι : X ↪ V) (outside : Finset V → C) (L L' : Finset X → C)
    (hX : 0 < Fintype.card X) (k : ℕ) :
    mass (hostEdgeWeight k)
        (changedLabels (transportHostSource ι outside L) (transportHostSource ι outside L')) ≤
      mass (hostEdgeWeight k) (changedLabels L L') := by
  rw [changedLabels_transportHostSource]
  exact mass_host_image_le ι hX k _

end SingletonTransfer.Regularity.VertexRefinement
