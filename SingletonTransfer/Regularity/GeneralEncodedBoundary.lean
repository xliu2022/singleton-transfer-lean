module

public import SingletonTransfer.Regularity.CardinalUniformSelectedRankCompletion
public import SingletonTransfer.Regularity.HierarchyFaceEncodingExact

/-!
# Uniform actual profile volumes for bounded finite index types

The numerical index bound fixes one positive profile-volume floor before
the actual index type, vertex classes and balanced hierarchy. Exact
hierarchy encoding transfers that floor to the actual face-partition cells.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex FacePartition

universe u v

attribute [local instance] Classical.propDecidable

local instance generalEncodedBoundaryFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

/-- A numerical profile-volume denominator that dominates every actual
index set with at most `t` elements. -/
def boundedProfileDensityFloor (t r : ℕ) (a : ℕ → ℕ) (σ : ℝ) : ℝ :=
  (1 - σ) / Fintype.card (Profile (Fin t) r a)

theorem boundedProfileDensityFloor_pos (t r : ℕ) (a : ℕ → ℕ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 r, 0 < a j)
    {σ : ℝ} (hσ : σ < 1) : 0 < boundedProfileDensityFloor t r a σ :=
  div_pos (sub_pos.mpr hσ)
    (Nat.cast_pos.mpr (card_profile_pos (Fin t) r a ha1 ha))

/-- The numerical floor is no larger than the actual profile floor. -/
theorem boundedProfileDensityFloor_le_of_index_bound
    {I : Type u} [Fintype I] {t r : ℕ} (a : ℕ → ℕ)
    (hI : Fintype.card I ≤ t) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 r, 0 < a j) {σ : ℝ} (hσ : σ < 1) :
    boundedProfileDensityFloor t r a σ ≤ (1 - σ) / Fintype.card (Profile I r a) :=
  div_le_div_of_nonneg_left (sub_pos.mpr hσ).le
    (Nat.cast_pos.mpr (card_profile_pos I r a ha1 ha))
    (by exact_mod_cast card_profile_le_card_fin I t r a ha1 ha hI)

/-- Balance gives a uniform actual local-fibre volume, including every
nonempty local profile without an additional realization assumption. -/
theorem BalancedProfiles.local_labelCell_volume_of_index_bound
    {I : Type u} [Fintype I] {V : I → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {r t n : ℕ} {a : ℕ → ℕ} {σ : ℝ} {P : Labeling V r a}
    (hbalance : BalancedProfiles P σ) (hI : Fintype.card I ≤ t)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 r, 0 < a j) (hσ : σ < 1)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (X : Finset I) (p : Profile X r a)
    (hp : (labelCell (ofAssignment (P.restrict X)) p).Nonempty) :
    boundedProfileDensityFloor t r a σ * (n : ℝ) ^ X.card ≤
      (labelCell (ofAssignment (P.restrict X)) p).card := by
  have hρI : boundedProfileDensityFloor t r a σ ≤
      (1 - σ) / Fintype.card (Profile I r a) :=
    div_le_div_of_nonneg_left (sub_pos.mpr hσ).le
      (Nat.cast_pos.mpr (card_profile_pos I r a ha1 ha))
      (by exact_mod_cast card_profile_le_card_fin I t r a ha1 ha hI)
  exact (mul_le_mul_of_nonneg_right hρI (by positivity)).trans
    (hbalance.local_labelCell_volume_pow hsize X p hp)

/-- The exact encoded face-partition cell is a genuine local profile
fibre, so its volume has the same numerical lower bound. -/
theorem BalancedProfiles.encoded_cell_volume_of_index_bound
    {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
    [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
    {k t n : ℕ} {a : ℕ → ℕ} {σ : ℝ} {P : Labeling V (k - 1) a}
    (hbalance : BalancedProfiles P σ) (hk : 0 < k)
    (hI : Fintype.card I ≤ t) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 (k - 1), 0 < a j) (hσ : σ < 1)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (e : Face k I) (p : (P.asFacePartition (k := k)).Profile e)
    (hp : ((P.asFacePartition (k := k)).cell e p).Nonempty) :
    boundedProfileDensityFloor t (k - 1) a σ * (n : ℝ) ^ k ≤
      ((P.asFacePartition (k := k)).cell e p).card := by
  obtain ⟨x, hx⟩ := hp
  have hx' := ((P.asFacePartition (k := k)).mem_cell e p x).mp hx
  rw [← hx', asFacePartition_cell_eq_fiber (k := k) P hk e x]
  have hlocal := hbalance.local_labelCell_volume_of_index_bound hI ha1 ha hσ hsize
    e.val (ofAssignment (P.restrict e.val) x) (by
      exact ⟨x, by simp only [mem_labelCell]⟩)
  simpa only [e.property, local_labelCell_eq_fiber] using hlocal

end SingletonTransfer.Regularity.ComplexPartition
