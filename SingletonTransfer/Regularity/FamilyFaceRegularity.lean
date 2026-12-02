module

public import SingletonTransfer.Regularity.FamilyFaceEnergy
public import SingletonTransfer.Regularity.ScheduledFaceBound

/-!
# Common face regularity for a finite family

A failing colour and constituent supply a shared-face witness refinement.
The energy summed over all colours and constituents increases by `δ⁴`.
The number of tests is evaluated on the output partition's actual size
vector; its prescribed function need not be monotone. The initial face
partition is retained by refinement.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

section Iteration

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {J : Type w} [Fintype J]

/-- Either every member has small actual irregular mass on every
constituent, or the common family energy has grown by `n * δ⁴`. -/
theorem exists_family_refinement_or_energy (P : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (n : ℕ) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t n) ∧
      ((∀ j e, Q.badMass e (E j e) (r Q.size) δ < δ) ∨
        δ ^ 4 * (n : ℝ) ≤ Q.familyEnergy E) := by
  induction n with
  | zero =>
    refine ⟨P, Refines.refl P, ht, Or.inr ?_⟩
    simpa only [Nat.cast_zero, mul_zero] using P.familyEnergy_nonneg E
  | succ n ih =>
    obtain ⟨Q, hQP, hsize, hout⟩ := ih
    by_cases hgood : ∀ j e, Q.badMass e (E j e) (r Q.size) δ < δ
    · exact ⟨Q, hQP,
        fun X => (hsize X).trans (scheduledFaceRefinementBound_le_succ k r t n),
        Or.inl hgood⟩
    · have henergy := hout.resolve_left hgood
      obtain ⟨j, hj⟩ := not_forall.mp hgood
      obtain ⟨e, he⟩ := not_forall.mp hj
      obtain ⟨R, hRQ, hRsize, hstep⟩ :=
        Q.exists_regularity_step e (E j e) (r Q.size) hδ (le_of_not_gt he)
      refine ⟨R, hRQ.trans hQP, ?_, Or.inr ?_⟩
      · intro X
        rw [scheduledFaceRefinementBound_succ]
        refine (hRsize X).trans ?_
        apply Nat.mul_le_mul (hsize X)
        exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
          (Nat.mul_le_mul (Q.profile_card_le hsize e) (testSchedule_le r Q.size hsize))
      · have htotal := hRQ.familyEnergy_increment_of_profile E j e hstep
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [henergy, htotal]

/-- One actual common refinement handles the whole finite family.
Its class bound is independent of the cluster orders and of the edge sets. -/
theorem exists_bounded_family_face_regularity (P : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (Fintype.card J : ℝ) * Fintype.card (Face k I) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      (∀ j e, Q.badMass e (E j e) (r Q.size) δ < δ) := by
  obtain ⟨Q, hQP, hsize, hgood | henergy⟩ :=
    P.exists_family_refinement_or_energy E r hδ ht L
  · exact ⟨Q, hQP, hsize, hgood⟩
  · exact (not_lt_of_ge (henergy.trans (Q.familyEnergy_le_card E)) hL).elim

end Iteration

/-- The bound is selected before the cluster orders, initial partition,
colour type and actual edge sets. Only a bound on the number of colours
and the size of the prescribed initial face partition is needed. -/
theorem exists_family_face_regularity_bound (k m c t₀ : ℕ)
    (r : (Face (k - 1) (Fin m) → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, t₀ ≤ t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P : FacePartition k (Fin m) V), (∀ X, P.size X ≤ t₀) →
        ∀ (E : J → ∀ e : Face k (Fin m), Finset (LocalVertices V e.val)),
        ∃ Q : FacePartition k (Fin m) V, Q.Refines P ∧
          (∀ X, Q.size X ≤ t) ∧ ∀ j e, Q.badMass e (E j e) (r Q.size) δ < δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt (((c : ℝ) * m.choose k) / δ ^ 4)
  have hL' : (c : ℝ) * m.choose k < δ ^ 4 * (L : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ 4)).mp hL
    simpa only [mul_comm] using h
  refine ⟨scheduledFaceRefinementBound k r t₀ L,
    le_scheduledFaceRefinementBound k r t₀ L, ?_⟩
  intro V _ _ J _ hJ P hP E
  apply P.exists_bounded_family_face_regularity E r hδ hP L
  have hJ' : (Fintype.card J : ℝ) ≤ c := by exact_mod_cast hJ
  have hcard : Fintype.card (Face k (Fin m)) = m.choose k := by
    simp only [Face.card, Fintype.card_fin]
  rw [hcard]
  exact (mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg _)).trans_lt hL'

end SingletonTransfer.Regularity.FacePartition
