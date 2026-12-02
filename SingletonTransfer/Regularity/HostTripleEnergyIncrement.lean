module

public import SingletonTransfer.Regularity.HostEnergyIncrement
public import SingletonTransfer.Regularity.HierarchyFaceEncodingExact
public import SingletonTransfer.Regularity.TripleHostMassBudget

/-!
# An actual triple-family increment in the fixed original host

The same original host source and outside labels occur in both actual
patched partitions. Exact energy transport and the retained crossing-triple
mass bound turn an average raw family increment into a strict original-host
increment independent of the number of child classes. The old patch is
the actual hierarchy-profile partition, not an independently supplied
comparison energy.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel Reduced.Sampling FacePartition ComplexPartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V]
  {J : Type v} [Fintype J] {W : J → Type w} [∀ j, Fintype (W j)]
  {B : Type z} [Fintype B] {a : ℕ → ℕ} {s k c h : ℕ}

/-- The actual restricted hierarchy profiles have their precise uniformly
normalized family energy inside the original-host patch. -/
theorem partitionColourEnergy_host_hierarchy_patch_eq
    (ι : Sigma W ↪ V) (p : Finset V → B) (H : Finset V → Fin c)
    (P : Labeling W s a) (hsize : ∀ j, Fintype.card (W j) = h) :
    partitionColourEnergy (hostEdgeWeight k)
        (patchHostHierarchyPartition (k := k) ι p P) H =
      partitionColourEnergy (outsideWeight (hostAssignmentEmbedding (k := k) ι)
        (hostEdgeWeight k)) p H +
      ((k.factorial : ℝ) * (h : ℝ) ^ k / (Fintype.card V : ℝ) ^ k) *
        hierarchyColourEnergy (k := k) P (hostFaceSource (fun E => H (E.image ι))) := by
  have hfamily : (∑ e : Face k J,
      partitionColourEnergy (uniformWeight (LocalVertices W e.val))
        (ofAssignment (P.restrict e.val))
        (hostFaceSource (fun E => H (E.image ι)) e)) =
      hierarchyColourEnergy (k := k) P (hostFaceSource (fun E => H (E.image ι))) := by
    unfold partitionColourEnergy hierarchyColourEnergy
    exact Finset.sum_comm
  simpa only [patchHostHierarchyPartition, hfamily] using
    partitionColourEnergy_host_patch_eq ι p H
      (fun e : Face k J => ofAssignment (P.restrict e.val)) hsize

variable [LinearOrder J]

/-- Exact face-profile encoding does not change even the patched
original-host energy of the old hierarchy. -/
theorem partitionColourEnergy_host_asFacePartition [∀ j, Nonempty (W j)]
    (ι : Sigma W ↪ V) (p : Finset V → B) (H : Finset V → Fin c)
    (P : Labeling W (k - 1) a) (hk : 0 < k)
    (hsize : ∀ j, Fintype.card (W j) = h) :
    partitionColourEnergy (hostEdgeWeight k)
        (patchHostFacePartition ι p P.asFacePartition.profile) H =
      partitionColourEnergy (hostEdgeWeight k)
        (patchHostHierarchyPartition (k := k) ι p P) H := by
  rw [partitionColourEnergy_host_profile_patch_eq ι p H P.asFacePartition hsize,
    partitionColourEnergy_host_hierarchy_patch_eq ι p H P hsize,
    familyEnergy_asFacePartition P hk]

/-- An actual raw triple refinement with an average gap gives a strict
fixed-host potential increment. Both sides use exactly the same source H,
outside labels p, embedded child classes, and original-host weight. -/
theorem partitionColourEnergy_host_triple_gain_of_hierarchy_gap
    (ι : Sigma W ↪ V) (p : Finset V → B) (H : Finset V → Fin c)
    (P : Labeling W 2 a) (A : FacePartition 3 J W)
    (hsize : ∀ j, Fintype.card (W j) = h)
    (ht : 3 ≤ Fintype.card J) (hh : 0 < h) (hN : 0 < Fintype.card V)
    {ρ δ : ℝ} (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (Fintype.card V : ℝ) ≤ Fintype.card (Sigma W))
    (hgap : δ ^ 2 * Fintype.card (Face 3 J) <
      A.familyEnergy (fun j e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) j) -
        hierarchyColourEnergy (k := 3) P (hostFaceSource (fun E => H (E.image ι)))) :
    partitionColourEnergy (hostEdgeWeight 3)
        (patchHostHierarchyPartition (k := 3) ι p P) H +
      δ ^ 2 * (2 / 9 : ℝ) * (1 - ρ) ^ 3 <
      partitionColourEnergy (hostEdgeWeight 3)
        (patchHostFacePartition ι p A.profile) H := by
  let instHostTripleGainNonempty : ∀ j, Nonempty (W j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [hsize j]; exact hh)
  have hretained' : (1 - ρ) * (Fintype.card V : ℝ) ≤ (Fintype.card J : ℝ) * h := by
    simpa only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_id] using hretained
  have hgain := triple_host_gain_of_average_family_gap (δ := δ) ht hh hN hρ hretained'
    (by simpa only [Face.card] using hgap)
  have hexact := partitionColourEnergy_host_profile_patch_sub (k := 3) ι p H
    P.asFacePartition A hsize
  rw [familyEnergy_asFacePartition (k := 3) P (by decide)
      (hostFaceSource (k := 3) (fun E => H (E.image ι))),
    partitionColourEnergy_host_asFacePartition (k := 3) ι p H P (by decide) hsize] at hexact
  norm_num only [Nat.factorial, Nat.cast_ofNat] at hexact
  rw [← hexact] at hgain
  linarith only [hgain]

end SingletonTransfer.Regularity.VertexRefinement
