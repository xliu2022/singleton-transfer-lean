module

public import SingletonTransfer.Regularity.RankOriginalSourceRegularity
public import SingletonTransfer.Regularity.RankThreeOriginalProfileCleaning
public import SingletonTransfer.Regularity.BalancedProfileMarginals
public import SingletonTransfer.Regularity.Cleaning

/-!
# Actual original-source profile cleaning at every rank

Balanced profile counts convert the actual original-source exceptional
assignment count to a fraction of bad profiles. The profile cardinality
cancels. A genuine index subset is then selected on which every constituent
has the requested small bad-profile fraction, before applying reduced
density extraction to the original host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition

universe u v

attribute [local instance] Classical.propDecidable

private theorem fraction_le_transport {T : Type*} {F₁ F₂ : Fintype T}
    {B : Finset T} {b : ℝ} (h : @ProfileMass.fraction T F₁ B ≤ b) :
    @ProfileMass.fraction T F₂ B ≤ b := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  cases hF
  exact h

private theorem filter_count_le_transport {T : Type*} {F₁ F₂ G₁ G₂ : Fintype T}
    {p : T → Prop} {D₁ D₂ : DecidablePred p} {η : ℝ}
    (h : ((@Finset.filter T p D₁ (@Finset.univ T F₁)).card : ℝ) ≤
      η * @Fintype.card T G₁) :
    ((@Finset.filter T p D₂ (@Finset.univ T F₂)).card : ℝ) ≤
      η * @Fintype.card T G₂ := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  have hG : G₁ = G₂ := Subsingleton.elim _ _
  have hD : D₁ = D₂ := Subsingleton.elim _ _
  cases hF
  cases hG
  cases hD
  exact h

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {s k c q n : ℕ}

variable [∀ i, Nonempty (V i)]

/-- The true family edit budget controls the sum of bad-profile fractions
without a factor for the final alphabet or the original colour count. -/
theorem RankSourceSuccess.total_original_bad_profile_fraction_le
    (P : Labeling V (k - 1) a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    {γ ν ε θ σ : ℝ} (hs : RankSourceSuccess P f q γ ν n)
    (hbalance : BalancedProfiles P σ) (hσ : σ < 1)
    (ha : ∀ j ∈ Finset.Icc 1 (k - 1), 0 < a j)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) :
    (∑ e : Face k I, ProfileMass.fraction (sourceIrregularProfiles P f q ε e)) ≤
      (ν / (θ * (1 - σ))) * Fintype.card (Face k I) := by
  let bad (e : Face k I) : ℝ :=
    (irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
      (FaceTest q e) ε).card
  have hp : (0 : ℝ) < (n : ℝ) ^ k := pow_pos (Nat.cast_pos.mpr hn) _
  have hlocal (e : Face k I) : Fintype.card (LocalVertices V e.val) = n ^ k := by
    rw [LocalVertices.card_eq_pow hsize, e.property]
  have hface (e : Face k I) :
      ProfileMass.fraction (sourceIrregularProfiles P f q ε e) ≤
        (bad e / (n : ℝ) ^ k) / (1 - σ) := by
    have hm : ((Finset.univ.filter fun x : LocalVertices V e.val =>
        ofAssignment (P.restrict e.val) x ∈ sourceIrregularProfiles P f q ε e).card : ℝ) ≤
        (bad e / (n : ℝ) ^ k) * Fintype.card (LocalVertices V e.val) := by
      rw [preimage_sourceIrregularProfiles]
      change bad e ≤ (bad e / (n : ℝ) ^ k) *
        (Fintype.card (LocalVertices V e.val) : ℝ)
      rw [hlocal, Nat.cast_pow, div_mul_cancel₀ _ hp.ne']
    have hb := (hbalance.restrict ha e.val).bad_profile_fraction_le hσ
      (sourceIrregularProfiles P f q ε e) (filter_count_le_transport hm)
    exact fraction_le_transport hb
  have htotal := hs.total_original_irregularColourAssignments_le P f hγε hε hθ hbudget
  change (∑ e : Face k I, bad e) ≤
    (ν / θ) * Fintype.card (Face k I) * (n : ℝ) ^ k at htotal
  calc
    _ ≤ ∑ e : Face k I, (bad e / (n : ℝ) ^ k) / (1 - σ) :=
      Finset.sum_le_sum fun e _ => hface e
    _ = (∑ e : Face k I, bad e) / ((n : ℝ) ^ k * (1 - σ)) := by
      simp only [← Finset.sum_div, div_div]
    _ ≤ ((ν / θ) * Fintype.card (Face k I) * (n : ℝ) ^ k) /
        ((n : ℝ) ^ k * (1 - σ)) :=
      div_le_div_of_nonneg_right htotal (mul_pos hp (sub_pos.mpr hσ)).le
    _ = _ := by
      have hσne : 1 - σ ≠ 0 := (sub_pos.mpr hσ).ne'
      field_simp

/-- Choose a genuine prescribed-size set of cluster indices on which each
constituent has few bad original-source profiles. No face labels are fixed
or collapsed in this selection. -/
theorem RankSourceSuccess.exists_original_regular_subset
    (P : Labeling V (k - 1) a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c)
    {γ ν ε θ σ β : ℝ} {m : ℕ} (hs : RankSourceSuccess P f q γ ν n)
    (hbalance : BalancedProfiles P σ) (hσ : σ < 1)
    (ha : ∀ j ∈ Finset.Icc 1 (k - 1), 0 < a j)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε)
    (hm : k ≤ m) (hmI : m ≤ Fintype.card I)
    (hclean : (m.choose k : ℝ) * (ν / (θ * (1 - σ))) < β) :
    ∃ S : Finset I, S.card = m ∧ ∀ e : Face k I, e.val ⊆ S →
      ProfileMass.fraction (sourceIrregularProfiles P f q ε e) < β := by
  apply Cleaning.exists_subset_all_weights_lt_of_average
    (fun e => ProfileMass.fraction (sourceIrregularProfiles P f q ε e))
    (fun _ => ProfileMass.fraction_nonneg _) hm hmI
  · simpa only [Face.card] using
      hs.total_original_bad_profile_fraction_le P f hbalance hσ ha hn hsize
        hγε hε hθ hbudget
  · exact hclean

end SingletonTransfer.Regularity.ComplexPartition
