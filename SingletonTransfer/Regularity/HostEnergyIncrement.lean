module

public import SingletonTransfer.Regularity.SigmaPartitionEnergy
public import SingletonTransfer.Regularity.HostPartitionEnergy
public import SingletonTransfer.Regularity.FamilyFaceEnergy
public import SingletonTransfer.Regularity.FaceTestCount

/-!
# Exact raw energy increments in the fixed original host

An actual child assignment carries weight k! / N_old^k in the original
host. Retaining its child-face index in the partition label separates all
constituents. If every child class has order h, their uniformly normalized
family energy is therefore multiplied by exactly k! h^k / N_old^k.

Both compared partitions retain the same outside labels and read the same
actual original-host source. Their outside energies cancel exactly. No
decoding, refinement, small-error, or energy-comparison assumption is used
to obtain this identity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel Reduced.Sampling FacePartition

universe u v w z t r

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V]
  {J : Type v} [Fintype J] {W : J → Type w} [∀ j, Fintype (W j)]
  {A : Type z} [Fintype A] {C : Type t} [Fintype C] {k h : ℕ}
  {B : Face k J → Type r} [∀ e, Fintype (B e)]

/-- The exact weighted potential of a child-face patch, including the
unchanged outside contribution and the original-host volume factor. -/
theorem partitionColourEnergy_host_patch_eq
    (ι : Sigma W ↪ V) (p : Finset V → A) (H : Finset V → C)
    (L : ∀ e : Face k J, LocalVertices W e.val → B e)
    (hsize : ∀ j, Fintype.card (W j) = h) :
    partitionColourEnergy (hostEdgeWeight k) (patchHostFacePartition ι p L) H =
      partitionColourEnergy (outsideWeight (hostAssignmentEmbedding (k := k) ι)
        (hostEdgeWeight k)) p H +
      ((k.factorial : ℝ) * (h : ℝ) ^ k / (Fintype.card V : ℝ) ^ k) *
        ∑ e : Face k J, partitionColourEnergy (uniformWeight (LocalVertices W e.val))
          (L e) (hostFaceSource (fun E => H (E.image ι)) e) := by
  change partitionColourEnergy (hostEdgeWeight k)
    (patchPartition (hostAssignmentEmbedding ι) p (sigmaPartition L)) H = _
  rw [partitionColourEnergy_patchPartition]
  congr 1
  have hweight : hostEdgeWeight k ∘ hostAssignmentEmbedding ι =
      fun _ : Σ e : Face k J, LocalVertices W e.val =>
        (k.factorial : ℝ) / (Fintype.card V : ℝ) ^ k := by
    funext x
    exact hostEdgeWeight_embeddedAssignmentEdge ι x
  have hcard (e : Face k J) : Fintype.card (LocalVertices W e.val) = h ^ k := by
    rw [LocalVertices.card_eq_pow hsize, e.property]
  rw [hweight, partitionColourEnergy_sigmaPartition_constant L _ _ hcard]
  have hfactor : (k.factorial : ℝ) / (Fintype.card V : ℝ) ^ k * (h ^ k : ℕ) =
      (k.factorial : ℝ) * (h : ℝ) ^ k / (Fintype.card V : ℝ) ^ k := by
    push_cast
    ring
  rw [hfactor]
  rfl

variable [LinearOrder J]

omit [∀ e, Fintype (B e)] in
/-- The actual face-partition family energy has exactly the required
normalization in the common original-host potential. -/
theorem partitionColourEnergy_host_profile_patch_eq
    (ι : Sigma W ↪ V) (p : Finset V → A) (H : Finset V → C)
    (P : FacePartition k J W) (hsize : ∀ j, Fintype.card (W j) = h) :
    partitionColourEnergy (hostEdgeWeight k)
        (patchHostFacePartition ι p P.profile) H =
      partitionColourEnergy (outsideWeight (hostAssignmentEmbedding (k := k) ι)
        (hostEdgeWeight k)) p H +
      ((k.factorial : ℝ) * (h : ℝ) ^ k / (Fintype.card V : ℝ) ^ k) *
        P.familyEnergy (fun c e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) c) := by
  have hfamily :
      (∑ e : Face k J, partitionColourEnergy (uniformWeight (LocalVertices W e.val))
        (P.profile e) (hostFaceSource (fun E => H (E.image ι)) e)) =
      P.familyEnergy (fun c e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) c) := by
    unfold partitionColourEnergy familyEnergy totalEnergy
    exact Finset.sum_comm
  simpa only [hfamily] using partitionColourEnergy_host_patch_eq ι p H P.profile hsize

omit [∀ e, Fintype (B e)] in
/-- A raw family-energy difference becomes an exact fixed-host energy
difference. The actual source and outside partition are identical on both
sides, and no error budget is lost in this conversion. -/
theorem partitionColourEnergy_host_profile_patch_sub
    (ι : Sigma W ↪ V) (p : Finset V → A) (H : Finset V → C)
    (P Q : FacePartition k J W) (hsize : ∀ j, Fintype.card (W j) = h) :
    partitionColourEnergy (hostEdgeWeight k) (patchHostFacePartition ι p Q.profile) H -
      partitionColourEnergy (hostEdgeWeight k) (patchHostFacePartition ι p P.profile) H =
      ((k.factorial : ℝ) * (h : ℝ) ^ k / (Fintype.card V : ℝ) ^ k) *
        (Q.familyEnergy (fun c e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) c) -
          P.familyEnergy (fun c e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) c)) := by
  rw [partitionColourEnergy_host_profile_patch_eq ι p H Q hsize,
    partitionColourEnergy_host_profile_patch_eq ι p H P hsize]
  ring

end SingletonTransfer.Regularity.VertexRefinement
