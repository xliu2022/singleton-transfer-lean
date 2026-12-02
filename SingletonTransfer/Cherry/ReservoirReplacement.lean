module

public import SingletonTransfer.Cherry.ReservoirLawBounds

/-!
# Replacing every target incidence by its reference gap law

Each pair's complete actual observation law is compared with fresh
independent reference-block observations, conditional on the pair variable.
The estimate includes every external target position.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel OrderedReservoir
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {Q D h r B : ℕ} {X : Type u} [Fintype X]

theorem Homogeneous.incidence_reference_block_distance
    {M : EvaluationModel Q (Fin (order h B)) X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 2 ≤ D) (hη : 0 ≤ η) (hB : 2 ≤ B)
    (p : Face 2 (Fin h)) (i : Fin h) (hi : i ∉ p.val) :
    mean (M.weight (targetPair p)) (fun x => lawDistance
      (blockLaw (M.incidenceBlock p i) x)
      (blockLaw (M.referenceBlock p (sourceGap p i)) x)) ≤
        (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η) := by
  by_cases hg : i.castSucc = referenceGap p (sourceGap p i)
  · have he : M.incidenceBlock p i = M.referenceBlock p (sourceGap p i) := by
      unfold incidenceBlock referenceBlock
      rw [hg]
    rw [he]
    simp only [lawDistance, sub_self, abs_zero, Finset.sum_const_zero]
    rw [mean_const (M.probability _)]
    exact mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)
  · apply hM.block_law_distance hD hη hB (targetPair p) (sourceGap p i)
      (block B i.castSucc) (block B (referenceGap p (sourceGap p i)))
      (fun u => block_in_sourceGap p i hi u)
      (fun u => reference_block_inGap p (sourceGap p i) u)
    intro u v
    rcases lt_or_gt_of_ne hg with h | h
    · exact ne_of_lt (block_lt_block _ _ h u v)
    · exact ne_of_gt (block_lt_block _ _ h v u)

def freshPairLaw (M : EvaluationModel Q (Fin (order (r+2) B)) X)
    (p : Face 2 (Fin (r+2))) : (Fin r → Fin Q) → ℝ :=
  mixtureLaw (M.weight (targetPair p)) (fun x =>
    piWeight (fun j => blockLaw
      (M.referenceBlock p (sourceGap p (ObservationShape.external p j))) x))

theorem probability_freshPairLaw (M : EvaluationModel Q (Fin (order (r+2) B)) X)
    (p : Face 2 (Fin (r+2))) (hB : 0 < B) :
    Palette.IsProbabilityWeight (M.freshPairLaw p) :=
  isProbabilityWeight_mixtureLaw (M.probability _)
    (fun x => isProbabilityWeight_pi (fun _ => isProbabilityWeight_blockLaw _ hB x))

theorem Homogeneous.freshPairLaw_distance
    {M : EvaluationModel Q (Fin (order (r+2) B)) X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 2 ≤ D) (hr : r ≤ D)
    (hη : 0 ≤ η) (hB : 2 ≤ B) (p : Face 2 (Fin (r+2))) :
    lawDistance (M.observationLaw p (target (r+2) B)) (M.freshPairLaw p) ≤
      η + (r : ℝ) * (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η) := by
  let L := blockJointLaw (M.weight (targetPair p))
    (fun j => M.incidenceBlock p (ObservationShape.external p j))
  have hactual : lawDistance (M.observationLaw p (target (r+2) B)) L ≤ η := by
    rw [lawDistance_comm]
    exact hM.incidenceBlockJointLaw_distance hr (by omega) p
  have hreplace : lawDistance L (M.freshPairLaw p) ≤
      (r : ℝ) * (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η) := by
    apply (lawDistance_mixture_pi_le (M.probability (targetPair p))
      (ν := fun x j => blockLaw (M.incidenceBlock p (ObservationShape.external p j)) x)
      (ξ := fun x j => blockLaw
        (M.referenceBlock p (sourceGap p (ObservationShape.external p j))) x)
      (fun x j => isProbabilityWeight_blockLaw _ (by omega) x)
      (fun x j => isProbabilityWeight_blockLaw _ (by omega) x)).trans
    calc
      _ ≤ ∑ _j : Fin r, (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η) := by
        apply Finset.sum_le_sum
        intro j _
        exact hM.incidence_reference_block_distance hD hη hB p
          (ObservationShape.external p j) (ObservationShape.external_not_mem p j)
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  exact (lawDistance_triangle _ L _).trans (add_le_add hactual hreplace)

end SingletonTransfer.Cherry.EvaluationModel
