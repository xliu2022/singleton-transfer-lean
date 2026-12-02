module

public import SingletonTransfer.Cherry.ReservoirCounting
public import SingletonTransfer.Palette.HomDensitySupport

/-!
# Reservoir counting with the exact shadow retention exponent

All original vertices and pair variables remain in the actual count.
Only used source colours need to be retained in the reference palette.
Unused colours integrate to one, giving the manuscript shadow exponent.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry.EvaluationModel

open WeightedKernel OrderedReservoir
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {r Q D B : ℕ} {X : Type u} [Fintype X]

theorem shadow_profile_seed_lower (M : EvaluationModel Q (Fin (order (r+2) B)) X)
    (hB : 0 < B) (H : KGraph 3 (Fin (r+2))) (R : Palette 3 (Fin Q))
    {p : (Fin 3 → Fin Q) → ℝ} (hp : Palette.IsProbabilityWeight p)
    {η : ℝ} (hclose : ∀ s : Face 2 (Fin (r+2)), lawDistance (M.referenceProfileLaw s) p ≤ η)
    (S : Finset (Fin 3 → Fin Q)) (hS : 0 < mass p S) {b : ℝ}
    (hseed : b ≤ Palette.homDensity H.facePalette (R.profilePalette.induce S)
      (normalizedRestriction p S)) :
    (mass p S) ^ (H.edgeShadow 2).card * b -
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
  have hrestrict := Palette.support_mass_pow_mul_homDensity_induce_le H.facePalette R.profilePalette hp S hS
  rw [KGraph.card_facePalette_support H (by decide)] at hrestrict
  have hmul := mul_le_mul_of_nonneg_left hseed
    (pow_nonneg hS.le (H.edgeShadow 2).card)
  linarith only [(abs_le.mp hdist').2, hrestrict, hmul]


theorem Homogeneous.count_ge_shadow_profile_seed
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
    (hbase : 0 ≤ mass (M.threeGapLaw p₀ v₀) S ^ (H.edgeShadow 2).card * b -
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) * η) :
    (mass (M.threeGapLaw p₀ v₀) S ^ (H.edgeShadow 2).card * b -
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) * η) ^ H.edges.card -
      (Fintype.card (Face 2 (Fin (r+2))) : ℝ) *
        (η + (r : ℝ) * (Q : ℝ) * Real.sqrt (2 / (B : ℝ) + 4 * η)) ≤
      M.count H (target (r+2) B) := by
  let R := M.relationPalette e₀
  have hseed' := M.shadow_profile_seed_lower (by omega) H R
    (M.probability_threeGapLaw p₀ v₀)
    (fun p => hM.referenceProfileLaw_distance hD (by omega) p p₀ v₀ hv₀)
    S hS hseed
  have hpow := (pow_le_pow_left₀ hbase hseed' H.edges.card).trans
    (M.reservoir_jensen (by omega) H R)
  have herr := hM.count_freshPairLaw_error (by omega) hr hη hB H R
    (fun e => hM.1 _ e₀)
  linarith only [hpow, (abs_le.mp herr).1]


end SingletonTransfer.Cherry.EvaluationModel
