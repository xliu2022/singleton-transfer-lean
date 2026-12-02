module

public import SingletonTransfer.Cherry.ObservationCounts
public import SingletonTransfer.Cherry.ReservoirReplacement
public import SingletonTransfer.Hypergraph.FacePaletteCounts
public import SingletonTransfer.Palette.HomDensityRestriction
public import SingletonTransfer.Palette.ProfileCompletion
public import SingletonTransfer.Weighted.ReusedLawReplacement

/-!
# Total errors in the actual target count and the reused profile seed

Both errors count actual source pair coordinates. The profile estimate
retains all isolated pairs and includes the exact normalization factor.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel OrderedReservoir
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {r Q D B : ℕ} {X : Type u} [Fintype X]

theorem Homogeneous.count_freshPairLaw_error
    {M : EvaluationModel Q (Fin (order (r+2) B)) X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 2 ≤ D) (hr : r ≤ D)
    (hη : 0 ≤ η) (hB : 2 ≤ B) (H : KGraph 3 (Fin (r+2)))
    (R : Palette 3 (Fin Q))
    (hR : ∀ e : Face 3 (Fin (r+2)),
      M.relation (Face.map (target (r+2) B).toEmbedding e) = R.tuples) :
    |M.count H (target (r+2) B) - lawCount H (fun _ => R.tuples) M.freshPairLaw| ≤
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) *
        (η + (r : ℝ) * (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η)) := by
  rw [M.count_eq_lawCount]
  have he : (fun e : Face 3 (Fin (r+2)) =>
      M.relation (Face.map (target (r+2) B).toEmbedding e)) = (fun _ => R.tuples) := funext hR
  rw [he]
  apply (abs_lawCount_sub_le H (fun _ => R.tuples)
    (fun p => M.isProbabilityWeight_observationLaw p _)
    (fun p => M.probability_freshPairLaw p (by omega))).trans
  calc
    _ ≤ ∑ _p : Face 2 (Fin (r+2)),
        (η + (r : ℝ) * (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η)) :=
      Finset.sum_le_sum fun p _ => hM.freshPairLaw_distance hD hr hη hB p
    _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]

theorem profile_seed_lower (M : EvaluationModel Q (Fin (order (r+2) B)) X)
    (hB : 0 < B) (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q))
    {p : (Fin 3 → Fin Q) → ℝ} (hp : Palette.IsProbabilityWeight p)
    {η : ℝ} (hclose : ∀ s : Face 2 (Fin (r+2)), lawDistance (M.referenceProfileLaw s) p ≤ η)
    (S : Finset (Fin 3 → Fin Q)) (hS : 0 < mass p S) {b : ℝ}
    (hseed : b ≤ Palette.homDensity H.facePalette (R.profilePalette.induce S)
      (normalizedRestriction p S)) :
    (mass p S) ^ Fintype.card (Face 2 (Fin (r+2))) * b -
        (Fintype.card (Face 2 (Fin (r+2))) : ℝ) * η ≤
      reusedObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
        M.referenceProfileLaw := by
  have hrel (_e : H.edges) (z : Fin 3 → Fin 3 → Fin Q) :
      indicator R.profilePalette.tuples z ∈ Set.Icc (0 : ℝ) 1 := by
    unfold indicator
    split_ifs <;> norm_num
  have hdist := abs_reusedObservationCount_sub_le
    (R := fun _ : H.edges => indicator R.profilePalette.tuples)
    (μ := fun _ : Face 2 (Fin (r+2)) => p) (ν := M.referenceProfileLaw)
    H.edgeFacePositions hrel
    (fun _ => hp) (fun s => M.probability_referenceProfileLaw s hB)
  have hsum : (∑ s : Face 2 (Fin (r+2)), lawDistance p (M.referenceProfileLaw s)) ≤
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) * η := by
    calc
      _ ≤ ∑ _s : Face 2 (Fin (r+2)), η :=
        Finset.sum_le_sum fun s _ => by rw [lawDistance_comm]; exact hclose s
      _ = _ := by simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdist' := hdist.trans hsum
  have heq : Palette.homDensity H.facePalette R.profilePalette p =
      reusedObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
        (fun _ => p) := by
    calc
      _ = _ := H.homDensity_facePalette_eq_reusedObservationCount R.profilePalette p
      _ = _ := by
        unfold reusedObservationCount
        exact mean_instances _ _ _ _
  rw [← heq] at hdist'
  have hrestrict := Palette.mass_pow_mul_homDensity_induce_le H.facePalette R.profilePalette hp.1 S hS
  have hmul := mul_le_mul_of_nonneg_left hseed
    (pow_nonneg hS.le (Fintype.card (Face 2 (Fin (r+2)))))
  linarith only [(abs_le.mp hdist').2, hrestrict, hmul]

end SingletonTransfer.Cherry.EvaluationModel
