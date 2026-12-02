module

public import SingletonTransfer.Regularity.JointDecodedPartitionEnergy
public import SingletonTransfer.Regularity.HostEdgeWeight
public import SingletonTransfer.Regularity.ComplexProfileRestriction

/-!
# Actual changing child systems in one original-host potential

The domain is the original host's finite vertex sets, with weight k! / N^k
on actual k-sets and zero elsewhere. Child assignments use the genuine
joint vertex embedding. Both the partition and the source retain their
old values off its image. A decoded joint source therefore controls the
energy loss with the original normalization and no outside-volume charge.

The energy theorem works at every rank for supplied actual decoded data.
Constructing those data from a rank-two host theorem only closes rank two;
it does not supply the compatible lower-face decoders needed at rank three.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel FacePartition ComplexPartition

universe u v w z t r

attribute [local instance] Classical.propDecidable

variable {V : Type u} [DecidableEq V] {J : Type v} {W : J → Type w}
  {A : Type z} {C : Type t} {k : ℕ} {B : Face k J → Type r}

/-- The already proved actual assignment map, bundled as an injection. -/
def hostAssignmentEmbedding (ι : Sigma W ↪ V) :
    (Σ e : Face k J, LocalVertices W e.val) ↪ Finset V :=
  ⟨embeddedAssignmentEdge ι, embeddedAssignmentEdge_injective ι⟩

/-- Place the actual child face labels in the original host partition,
while retaining all old labels outside the represented child assignments. -/
def patchHostFacePartition (ι : Sigma W ↪ V) (p : Finset V → A)
    (L : ∀ e : Face k J, LocalVertices W e.val → B e) :
    Finset V → A ⊕ (Σ e : Face k J, B e) :=
  patchPartition (hostAssignmentEmbedding ι) p (fun x => ⟨x.1, L x.1 x.2⟩)

variable [Fintype V] [Fintype J] [∀ j, Fintype (W j)]
  [Fintype A] [Fintype C] [∀ e, Fintype (B e)]

omit [Fintype J] [∀ j, Fintype (W j)] [Fintype A] [∀ e, Fintype (B e)] in
/-- Every later child system shares this fixed original-host capacity. -/
theorem host_partitionColourEnergy_le_card (p : Finset V → A) (H : Finset V → C) :
    partitionColourEnergy (hostEdgeWeight k) p H ≤ Fintype.card C := by
  have h := partitionColourEnergy_le_card_mul_mass (hostEdgeWeight_nonneg k) p H
  have hm : mass (hostEdgeWeight (A := V) k) Finset.univ ≤ 1 :=
    sum_hostEdgeWeight_le_one k
  exact h.trans (by simpa only [mul_one] using
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (Fintype.card C)))

/-- The actual joint decoder on child faces controls the potential on the
original host, with the exact k! / N^k normalization. The old partition and
original colour are read on the same genuinely embedded unordered set. -/
theorem partitionColourEnergy_host_patch_joint_le
    (ι : Sigma W ↪ V) (p : Finset V → A) (H : Finset V → C)
    (L : ∀ e : Face k J, LocalVertices W e.val → B e)
    (decode : ∀ e : Face k J, B e → A × C) :
    partitionColourEnergy (hostEdgeWeight k) p H ≤
      partitionColourEnergy (hostEdgeWeight k) (patchHostFacePartition ι p L)
        (liftFaceSource H ι (fun e x => (decode e (L e x)).2)) +
      (2 * Fintype.card C + 4) *
        ((k.factorial : ℝ) * colourEditCount
          (hostFaceSource (fun E => (p (E.image ι), H (E.image ι))))
          (fun e x => decode e (L e x)) / (Fintype.card V : ℝ) ^ k) := by
  let f : ∀ e : Face k J, LocalVertices W e.val → A × C :=
    hostFaceSource (fun E => (p (E.image ι), H (E.image ι)))
  let g : ∀ e : Face k J, LocalVertices W e.val → A × C :=
    fun e x => decode e (L e x)
  let S := changedLabels
    (fun x : Σ e : Face k J, LocalVertices W e.val => f x.1 x.2)
    (fun x => g x.1 x.2)
  have hm : mass (hostEdgeWeight k) (S.image (embeddedAssignmentEdge ι)) =
      (k.factorial : ℝ) * colourEditCount f g / (Fintype.card V : ℝ) ^ k := by
    rw [mass, sum_hostEdgeWeight_image_assignments]
    change (k.factorial : ℝ) *
      ((changedLabels (fun x : Σ e : Face k J, LocalVertices W e.val => f x.1 x.2)
        (fun x => g x.1 x.2)).card : ℝ) / (Fintype.card V : ℝ) ^ k = _
    rw [card_changedLabels_sigma_source f g]
  have he := partitionColourEnergy_patch_joint_le (hostEdgeWeight_nonneg k)
    (hostAssignmentEmbedding ι) p (fun x => (⟨x.1, L x.1 x.2⟩ : Σ e, B e))
    (fun z => decode z.1 z.2) H
  change partitionColourEnergy (hostEdgeWeight k) p H ≤
    partitionColourEnergy (hostEdgeWeight k) (patchHostFacePartition ι p L)
      (liftFaceSource H ι (fun e x => (decode e (L e x)).2)) +
    (2 * Fintype.card C + 4) * mass (hostEdgeWeight k) (S.image (embeddedAssignmentEdge ι)) at he
  rw [hm] at he
  exact he

end SingletonTransfer.Regularity.VertexRefinement

namespace SingletonTransfer.Regularity.ComplexPartition

open VertexRefinement FacePartition

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V]
  {J : Type v} [Fintype J] {W : J → Type w} [∀ j, Fintype (W j)]
  {A : Type z} [Fintype A] {C : Type t} [Fintype C] {s k : ℕ} {a : ℕ → ℕ}

/-- The common-host partition reads the whole actual restricted hierarchy
profile on each child face, with the face itself retained in its label. -/
def patchHostHierarchyPartition (ι : Sigma W ↪ V) (p : Finset V → A)
    (Q : Labeling W s a) : Finset V → A ⊕ (Σ e : Face k J, Profile e.val s a) :=
  patchHostFacePartition ι p (fun e => ofAssignment (Q.restrict e.val))

/-- An actual hierarchy profile decoder gives a genuine fixed-host energy
comparison. The premise is actual decoded data, never an energy bound. -/
theorem partitionColourEnergy_host_hierarchy_joint_le
    (ι : Sigma W ↪ V) (p : Finset V → A) (H : Finset V → C) (Q : Labeling W s a)
    (decode : ∀ e : Face k J, Profile e.val s a → A × C) :
    partitionColourEnergy (hostEdgeWeight k) p H ≤
      partitionColourEnergy (hostEdgeWeight k) (patchHostHierarchyPartition (k := k) ι p Q)
        (liftFaceSource H ι (fun e x => (decode e (ofAssignment (Q.restrict e.val) x)).2)) +
      (2 * Fintype.card C + 4) *
        ((k.factorial : ℝ) * colourEditCount
          (hostFaceSource (fun E => (p (E.image ι), H (E.image ι))))
          (fun e x => decode e (ofAssignment (Q.restrict e.val) x)) /
            (Fintype.card V : ℝ) ^ k) :=
  partitionColourEnergy_host_patch_joint_le ι p H
    (fun e => ofAssignment (Q.restrict e.val)) decode

end SingletonTransfer.Regularity.ComplexPartition
