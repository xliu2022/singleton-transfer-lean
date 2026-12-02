module

public import SingletonTransfer.Regularity.HostTripleEnergyIncrement
public import SingletonTransfer.Regularity.GeneralHostMassBudget

/-!
# Actual original-host hierarchy energy increments at arbitrary rank

The source, outside labels and embedded equal classes are identical on
both sides. The exact original-host transport identity converts an actual
average hierarchy gap into a positive gain independent of the current
number of classes and the current alphabet.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.VertexRefinement

open scoped BigOperators
open WeightedKernel Reduced.Sampling FacePartition ComplexPartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {V : Type u} [Fintype V] [DecidableEq V]
  {J : Type v} [Fintype J] [LinearOrder J] {W : J → Type w} [∀ j, Fintype (W j)]
  {B : Type z} [Fintype B] {a : ℕ → ℕ} {k c h : ℕ}

/-- Actual raw refinement and the actual old hierarchy are compared in
the same original-host potential, with no assumed energy transport. -/
theorem partitionColourEnergy_host_rank_gain_of_hierarchy_gap
    (ι : Sigma W ↪ V) (p : Finset V → B) (H : Finset V → Fin c)
    (P : Labeling W (k - 1) a) (A : FacePartition k J W) (hk : 0 < k)
    (hsize : ∀ j, Fintype.card (W j) = h)
    (ht : 0 < Fintype.card J) (hcollision : 2 * k.choose 2 ≤ Fintype.card J)
    (hh : 0 < h) (hN : 0 < Fintype.card V)
    {ρ δ : ℝ} (hρ : ρ ≤ 1)
    (hretained : (1 - ρ) * (Fintype.card V : ℝ) ≤ Fintype.card (Sigma W))
    (hgap : δ ^ 2 * Fintype.card (Face k J) <
      A.familyEnergy (fun j e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) j) -
        hierarchyColourEnergy (k := k) P (hostFaceSource (fun E => H (E.image ι)))) :
    partitionColourEnergy (hostEdgeWeight k)
        (patchHostHierarchyPartition (k := k) ι p P) H +
      δ ^ 2 * (1 / 2 : ℝ) * (1 - ρ) ^ k <
      partitionColourEnergy (hostEdgeWeight k)
        (patchHostFacePartition ι p A.profile) H := by
  let instGeneralHostGainNonempty : ∀ j, Nonempty (W j) := fun j =>
    Fintype.card_pos_iff.mp (by rw [hsize j]; exact hh)
  have hretained' : (1 - ρ) * (Fintype.card V : ℝ) ≤ (Fintype.card J : ℝ) * h := by
    simpa only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, Nat.cast_mul, Nat.cast_id] using hretained
  have hgain := rank_host_gain_of_average_family_gap (k := k) (δ := δ)
    ht hcollision hh hN hρ hretained' (by simpa only [Face.card] using hgap)
  have hexact := partitionColourEnergy_host_profile_patch_sub (k := k) ι p H
    P.asFacePartition A hsize
  rw [familyEnergy_asFacePartition (k := k) P hk
      (hostFaceSource (k := k) (fun E => H (E.image ι))),
    partitionColourEnergy_host_asFacePartition (k := k) ι p H P hk hsize] at hexact
  rw [← hexact] at hgain
  linarith only [hgain]

/-- Under half retention the actual hierarchy-to-raw step has a rank-only
gain floor, ready for a repair that consumes at most half that floor. -/
theorem partitionColourEnergy_host_rank_gain_of_half_retention
    (ι : Sigma W ↪ V) (p : Finset V → B) (H : Finset V → Fin c)
    (P : Labeling W (k - 1) a) (A : FacePartition k J W) (hk : 0 < k)
    (hsize : ∀ j, Fintype.card (W j) = h)
    (ht : 0 < Fintype.card J) (hcollision : 2 * k.choose 2 ≤ Fintype.card J)
    (hh : 0 < h) (hN : 0 < Fintype.card V) {δ : ℝ}
    (hretained : (1 / 2 : ℝ) * Fintype.card V ≤ Fintype.card (Sigma W))
    (hgap : δ ^ 2 * Fintype.card (Face k J) <
      A.familyEnergy (fun j e => labelCell (hostFaceSource (fun E => H (E.image ι)) e) j) -
        hierarchyColourEnergy (k := k) P (hostFaceSource (fun E => H (E.image ι)))) :
    partitionColourEnergy (hostEdgeWeight k)
        (patchHostHierarchyPartition (k := k) ι p P) H +
      δ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) <
      partitionColourEnergy (hostEdgeWeight k)
        (patchHostFacePartition ι p A.profile) H := by
  have hg := partitionColourEnergy_host_rank_gain_of_hierarchy_gap ι p H P A hk hsize
    ht hcollision hh hN (ρ := 1 / 2) (by norm_num)
    (by norm_num at hretained ⊢; exact hretained) hgap
  norm_num only [show (1 - (1 / 2 : ℝ)) = 1 / 2 by norm_num] at hg
  have heq : δ ^ 2 * (1 / 2 : ℝ) * (1 / 2 : ℝ) ^ k =
      δ ^ 2 * (1 / 2 : ℝ) ^ (k + 1) := by
    rw [pow_succ (1 / 2 : ℝ) k]
    ring
  rwa [heq] at hg

end SingletonTransfer.Regularity.VertexRefinement
