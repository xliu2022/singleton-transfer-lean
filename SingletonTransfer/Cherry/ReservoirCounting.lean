module

public import SingletonTransfer.Cherry.CountReplacement
public import SingletonTransfer.Cherry.FreshCountIdentity
public import SingletonTransfer.Cherry.ReferencePalette

/-!
# Quantitative counting from a genuine retained profile seed

The only input is the actual homomorphism density in the retained palette.
The count is over the actual target pair variables. Reservoir replacement,
fresh independent incidences, and finite Jensen give every displayed loss.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel OrderedReservoir

universe u
attribute [local instance] Classical.propDecidable
variable {r Q D B : ℕ} {X : Type u} [Fintype X]

theorem reservoir_jensen (M : EvaluationModel Q (Fin (order (r+2) B)) X)
    (hB : 0 < B) (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q)) :
    (reusedObservationCount H.edgeFacePositions (fun _ => indicator R.profilePalette.tuples)
      M.referenceProfileLaw) ^ H.edges.card ≤
        lawCount H (fun _ => R.tuples) M.freshPairLaw := by
  let μ := fun p : Face 2 (Fin (r+2)) => M.weight (targetPair p)
  let ν := fun (p : Face 2 (Fin (r+2))) (x : X) (g : Fin 3) =>
    blockLaw (M.referenceBlock p g) x
  exact ProfileExperiment.reusedCount_pow_le_lawCount_freshMixture H R
    (μ := μ) (ν := ν) (fun p => M.probability _)
    (fun p x g => isProbabilityWeight_blockLaw _ hB x)

theorem Homogeneous.count_ge_profile_seed
    {M : EvaluationModel Q (Fin (order (r+2) B)) X} {η : ℝ}
    (hM : M.Homogeneous D η) (hD : 3 ≤ D) (hr : r ≤ D)
    (hη : 0 ≤ η) (hB : 2 ≤ B) (H : KGraph 3 (Fin (r+2)))
    (e₀ : Face 3 (Fin (order (r+2) B)))
    (p₀ : Face 2 (Fin (order (r+2) B))) (v₀ : Fin 3 → Fin (order (r+2) B))
    (hv₀ : ∀ g, p₀.InGap g (v₀ g))
    (S : Finset (Fin 3 → Fin Q)) (hS : 0 < mass (M.threeGapLaw p₀ v₀) S)
    {b : ℝ}
    (hseed : b ≤ H.facePalette.homDensity (((M.relationPalette e₀).profilePalette).induce S)
      (normalizedRestriction (M.threeGapLaw p₀ v₀) S))
    (hbase : 0 ≤ mass (M.threeGapLaw p₀ v₀) S ^ Fintype.card (Face 2 (Fin (r+2))) * b -
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) * η) :
    (mass (M.threeGapLaw p₀ v₀) S ^ Fintype.card (Face 2 (Fin (r+2))) * b -
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) * η) ^ H.edges.card -
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) *
        (η + (r : ℝ) * (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η)) ≤
      M.count H (target (r+2) B) := by
  let R := M.relationPalette e₀
  have hseed' := M.profile_seed_lower (by omega) H R
    (M.probability_threeGapLaw p₀ v₀)
    (fun p => hM.referenceProfileLaw_distance hD (by omega) p p₀ v₀ hv₀)
    S hS hseed
  have hpow := (pow_le_pow_left₀ hbase hseed' H.edges.card).trans
    (M.reservoir_jensen (by omega) H R)
  have herr := hM.count_freshPairLaw_error (by omega) hr hη hB H R
    (fun e => hM.1 _ e₀)
  linarith only [hpow, (abs_le.mp herr).1]

end SingletonTransfer.Cherry.EvaluationModel
