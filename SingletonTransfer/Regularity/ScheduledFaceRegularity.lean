module

public import SingletonTransfer.Regularity.ScheduledFaceBound
public import SingletonTransfer.Regularity.SimultaneousFaceRegularity
public import SingletonTransfer.Regularity.TrivialPartition

/-!
# Simultaneous face regularity with an output-dependent test count

The test schedule may be any function of the entire actual face-size vector.
At each failed step we use the current schedule value, bounded by its finite
box envelope. The same fixed positive error gives the same energy increment,
so the iteration still terminates uniformly before cluster sizes are chosen.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

attribute [local instance] Classical.propDecidable

section Iteration

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]

/-- The energy alternative remains valid when the test count is evaluated
on the size vector of the actual partition at the current step. -/
theorem exists_scheduled_refinement_or_energy (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (n : ℕ) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t n) ∧
      ((∀ e : Face k I, Q.badMass e (E e) (r Q.size) δ < δ) ∨
        δ ^ 4 * (n : ℝ) ≤ Q.totalEnergy E) := by
  induction n with
  | zero =>
    refine ⟨P, Refines.refl P, ht, Or.inr ?_⟩
    simpa only [Nat.cast_zero, mul_zero] using P.totalEnergy_nonneg E
  | succ n ih =>
    obtain ⟨Q, hQP, hsize, hout⟩ := ih
    by_cases hgood : ∀ e : Face k I, Q.badMass e (E e) (r Q.size) δ < δ
    · exact ⟨Q, hQP,
        fun X => (hsize X).trans (scheduledFaceRefinementBound_le_succ k r t n),
        Or.inl hgood⟩
    · have henergy := hout.resolve_left hgood
      obtain ⟨e, he⟩ := not_forall.mp hgood
      obtain ⟨R, hRQ, hRsize, hstep⟩ :=
        Q.exists_regularity_step e (E e) (r Q.size) hδ (le_of_not_gt he)
      refine ⟨R, hRQ.trans hQP, ?_, Or.inr ?_⟩
      · intro X
        rw [scheduledFaceRefinementBound_succ]
        refine (hRsize X).trans ?_
        apply Nat.mul_le_mul (hsize X)
        exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
          (Nat.mul_le_mul (Q.profile_card_le hsize e) (testSchedule_le r Q.size hsize))
      · have htotal := hRQ.totalEnergy_increment E e hstep
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [henergy, htotal]

/-- One common bounded refinement is regular for exactly the number of
tests requested by its own output size vector. -/
theorem exists_bounded_scheduled_face_regularity (P : FacePartition k I V)
    (E : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) {t : ℕ}
    (ht : ∀ X, P.size X ≤ t) (L : ℕ)
    (hL : (Fintype.card (Face k I) : ℝ) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ scheduledFaceRefinementBound k r t L) ∧
      (∀ e : Face k I, Q.badMass e (E e) (r Q.size) δ < δ) := by
  obtain ⟨Q, hQP, hsize, hgood | henergy⟩ :=
    P.exists_scheduled_refinement_or_energy E r hδ ht L
  · exact ⟨Q, hQP, hsize, hgood⟩
  · exact (not_lt_of_ge (henergy.trans (Q.totalEnergy_le_card E)) hL).elim

end Iteration

/-- The size bound is chosen before the finite nonempty clusters and the
actual constituent edge sets. The schedule is arbitrary and is evaluated
on the output partition, not on this uniform upper bound. -/
theorem exists_scheduled_face_regularity_bound (k m : ℕ)
    (r : (Face (k - 1) (Fin m) → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (E : ∀ e : Face k (Fin m), Finset (LocalVertices V e.val)),
        ∃ P : FacePartition k (Fin m) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e, P.badMass e (E e) (r P.size) δ < δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt ((m.choose k : ℝ) / δ ^ 4)
  have hL' : (m.choose k : ℝ) < δ ^ 4 * (L : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ 4)).mp hL
    simpa only [mul_comm] using h
  refine ⟨scheduledFaceRefinementBound k r 1 L,
    Nat.lt_of_lt_of_le Nat.zero_lt_one (le_scheduledFaceRefinementBound k r 1 L), ?_⟩
  intro V _ _ E
  obtain ⟨P, _hP, hsize, hgood⟩ :=
    (trivial k (Fin m) V).exists_bounded_scheduled_face_regularity E r hδ
      (t := 1) (by intro X; exact le_rfl) L (by
        simpa only [Face.card, Fintype.card_fin] using hL')
  exact ⟨P, hsize, hgood⟩

end SingletonTransfer.Regularity.FacePartition
