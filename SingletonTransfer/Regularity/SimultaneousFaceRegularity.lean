module

public import SingletonTransfer.Regularity.FaceRegularityBound
public import SingletonTransfer.Regularity.FaceRegularityStep

/-!
# Simultaneous face regularity on fixed clusters

Shared-face refinement increases the total profile energy, summed over all
constituents. Each constituent contributes at most one. Refining a constituent
with large irregular mass therefore cannot continue indefinitely.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open scoped BigOperators
open WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)]

/-- Sum of the actual uniform profile energies of all `k`-constituents. -/
def totalEnergy (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val)) : ℝ :=
  ∑ e : Face k I, partitionEnergy (uniformWeight (LocalVertices V e.val))
    (P.profile e) (indicator (E e))

variable [∀ i, Nonempty (V i)]

theorem totalEnergy_nonneg (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    0 ≤ P.totalEnergy E := by
  apply Finset.sum_nonneg
  intro e _
  exact partitionEnergy_nonneg isProbabilityWeight_uniformWeight.1 _ _

/-- The total energy is bounded by the actual number of constituents. -/
theorem totalEnergy_le_card (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    P.totalEnergy E ≤ Fintype.card (Face k I) := by
  calc
    _ ≤ ∑ _e : Face k I, (1 : ℝ) := by
      apply Finset.sum_le_sum
      intro e _
      apply partitionEnergy_le_one isProbabilityWeight_uniformWeight
      intro x
      unfold WeightedKernel.indicator
      split_ifs <;> norm_num
    _ = _ := by simp

/-- A shared-face refinement increases every constituent's energy, hence
also their sum. -/
theorem Refines.totalEnergy_mono {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val)) :
    P.totalEnergy E ≤ Q.totalEnergy E := by
  apply Finset.sum_le_sum
  intro e _
  exact hQP.profile_energy_mono e isProbabilityWeight_uniformWeight.1 (indicator (E e))

/-- A gain on one constituent is a gain on the total energy, since all
other constituents have nonnegative energy increments. -/
theorem Refines.totalEnergy_increment {P Q : FacePartition k I V}
    (hQP : Q.Refines P)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val)) (e : Face k I)
    {a : ℝ}
    (hinc : partitionEnergy (uniformWeight (LocalVertices V e.val))
      (P.profile e) (indicator (E e)) + a ≤
      partitionEnergy (uniformWeight (LocalVertices V e.val))
        (Q.profile e) (indicator (E e))) :
    P.totalEnergy E + a ≤ Q.totalEnergy E := by
  let D (f : Face k I) :=
    partitionEnergy (uniformWeight (LocalVertices V f.val)) (Q.profile f) (indicator (E f)) -
      partitionEnergy (uniformWeight (LocalVertices V f.val)) (P.profile f) (indicator (E f))
  have hD (f : Face k I) : 0 ≤ D f := sub_nonneg.mpr
    (hQP.profile_energy_mono f isProbabilityWeight_uniformWeight.1 (indicator (E f)))
  have hsingle : D e ≤ ∑ f : Face k I, D f :=
    Finset.single_le_sum (fun f _ => hD f) (Finset.mem_univ e)
  have hsum : (∑ f : Face k I, D f) = Q.totalEnergy E - P.totalEnergy E := by
    simp only [D, totalEnergy, Finset.sum_sub_distrib]
  rw [hsum] at hsingle
  dsimp only [D] at hsingle
  linarith

/-- After `n` shared-face refinements, either all constituents have small
irregular mass or the total energy has grown by at least `n * δ⁴`. -/
theorem exists_common_refinement_or_energy (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (q : ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (n : ℕ) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ faceRefinementBound k q t n) ∧
      ((∀ e : Face k I, Q.badMass e (E e) q δ < δ) ∨
        δ ^ 4 * (n : ℝ) ≤ Q.totalEnergy E) := by
  induction n with
  | zero =>
    refine ⟨P, Refines.refl P, ht, Or.inr ?_⟩
    simpa only [Nat.cast_zero, mul_zero] using P.totalEnergy_nonneg E
  | succ n ih =>
    obtain ⟨Q, hQP, hsize, hout⟩ := ih
    by_cases hgood : ∀ e : Face k I, Q.badMass e (E e) q δ < δ
    · exact ⟨Q, hQP,
        fun X => (hsize X).trans (faceRefinementBound_le_succ k q t n),
        Or.inl hgood⟩
    · have henergy := hout.resolve_left hgood
      obtain ⟨e, he⟩ := not_forall.mp hgood
      obtain ⟨R, hRQ, hRsize, hstep⟩ :=
        Q.exists_regularity_step e (E e) q hδ (le_of_not_gt he)
      refine ⟨R, hRQ.trans hQP, ?_, Or.inr ?_⟩
      · intro X
        rw [faceRefinementBound_succ]
        refine (hRsize X).trans ?_
        apply Nat.mul_le_mul (hsize X)
        exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
          (Nat.mul_le_mul_right q (Q.profile_card_le hsize e))
      · have htotal := hRQ.totalEnergy_increment E e hstep
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [henergy, htotal]

/-- A common bounded face refinement makes the actual irregular mass
less than `δ` on every constituent of the fixed cluster system. The bound
depends on the number of constituents, not on the cluster orders. -/
theorem exists_bounded_simultaneous_face_regularity (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (q : ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (Fintype.card (Face k I) : ℝ) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ faceRefinementBound k q t L) ∧
      (∀ e : Face k I, Q.badMass e (E e) q δ < δ) := by
  obtain ⟨Q, hQP, hsize, hgood | henergy⟩ :=
    P.exists_common_refinement_or_energy E q hδ ht L
  · exact ⟨Q, hQP, hsize, hgood⟩
  · exact (not_lt_of_ge (henergy.trans (Q.totalEnergy_le_card E)) hL).elim

end SingletonTransfer.Regularity.FacePartition
