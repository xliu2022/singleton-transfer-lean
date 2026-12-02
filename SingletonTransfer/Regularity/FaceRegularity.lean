module

public import SingletonTransfer.Regularity.FaceRegularityBound
public import SingletonTransfer.Regularity.FaceRegularityStep

/-!
# Bounded relative regularity on one actual constituent

Repeated shared-face witness refinements terminate because each failed
constituent gains `δ^4` energy and the energy is at most one. The result is
a genuine face partition with explicitly bounded nonempty classes and small
actual irregular mass. This theorem concerns one constituent; it imposes no
multilevel equitable-complex or embedding conclusion.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- After a bounded number of actual witness refinements, either the bad
mass is below `δ` or the accumulated energy is at least `n*δ^4`. -/
theorem exists_regularity_refinement_or_energy (P : FacePartition k I V)
    (e : Face k I) [Nonempty (LocalVertices V e.val)]
    (E : Finset (LocalVertices V e.val)) (q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : ∀ X, P.size X ≤ t) (n : ℕ) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ faceRefinementBound k q t n) ∧
      (Q.badMass e E q δ < δ ∨ δ ^ 4 * (n : ℝ) ≤ Q.profileEnergy e E) := by
  induction n with
  | zero =>
    refine ⟨P, Refines.refl P, ht, Or.inr ?_⟩
    simpa only [Nat.cast_zero, mul_zero] using P.profileEnergy_nonneg e E
  | succ n ih =>
    obtain ⟨Q, hQP, hsize, hout⟩ := ih
    by_cases hgood : Q.badMass e E q δ < δ
    · exact ⟨Q, hQP,
        fun X => (hsize X).trans (faceRefinementBound_le_succ k q t n),
        Or.inl hgood⟩
    · have henergy := hout.resolve_left hgood
      obtain ⟨R, hRQ, hRsize, hstep⟩ :=
        Q.exists_regularity_step e E q hδ (le_of_not_gt hgood)
      refine ⟨R, hRQ.trans hQP, ?_, Or.inr ?_⟩
      · intro X
        rw [faceRefinementBound_succ]
        refine (hRsize X).trans ?_
        apply Nat.mul_le_mul (hsize X)
        exact Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
          (Nat.mul_le_mul_right q (Q.profile_card_le hsize e))
      · rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [henergy, hstep]

/-- More than `δ⁻⁴` possible increments force a bounded shared-face
refinement whose actual irregular mass is less than `δ`. -/
theorem exists_bounded_face_regularity (P : FacePartition k I V)
    (e : Face k I) [Nonempty (LocalVertices V e.val)]
    (E : Finset (LocalVertices V e.val)) (q : ℕ) {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : ∀ X, P.size X ≤ t) (L : ℕ) (hL : 1 < δ ^ 4 * (L : ℝ)) :
    ∃ Q : FacePartition k I V, Q.Refines P ∧
      (∀ X, Q.size X ≤ faceRefinementBound k q t L) ∧ Q.badMass e E q δ < δ := by
  obtain ⟨Q, hQP, hsize, hgood | henergy⟩ :=
    P.exists_regularity_refinement_or_energy e E q hδ ht L
  · exact ⟨Q, hQP, hsize, hgood⟩
  · exact (not_lt_of_ge (henergy.trans (Q.profileEnergy_le_one e E)) hL).elim

/-- The normalized bad-mass condition is exactly a bound on the number of
actual crossing assignments in irregular polyads. -/
theorem badMass_lt_iff_irregularMass_lt (P : FacePartition k I V)
    (e : Face k I) [Nonempty (LocalVertices V e.val)]
    (E : Finset (LocalVertices V e.val)) (q : ℕ) (δ : ℝ) :
    P.badMass e E q δ < δ ↔
      P.irregularMass e Finset.univ
        (fun p => RegularOn E (P.cell e p) (FaceTest q e)
          (relativeDensity E (P.cell e p)) δ) <
        δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
  rw [P.badMass_eq_irregularMass_div]
  exact div_lt_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)

omit [LinearOrder I] [∀ i, Fintype (V i)] in
/-- The iteration count is chosen before the uniformity, test count, size
bound, finite clusters, actual edge set and initial face partition. -/
theorem exists_uniform_face_regularity_bound {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ (k q t : ℕ) (I : Type u) [LinearOrder I]
      (V : I → Type v) [∀ i, Fintype (V i)] (P : FacePartition k I V)
      (e : Face k I) [Nonempty (LocalVertices V e.val)]
      (E : Finset (LocalVertices V e.val)),
      (∀ X, P.size X ≤ t) →
      ∃ Q : FacePartition k I V, Q.Refines P ∧
        (∀ X, Q.size X ≤ faceRefinementBound k q t L) ∧ Q.badMass e E q δ < δ := by
  obtain ⟨L, hL⟩ := exists_nat_gt (1 / δ ^ 4)
  have hL' : 1 < δ ^ 4 * (L : ℝ) := by
    have h := (div_lt_iff₀ (pow_pos hδ 4)).mp hL
    simpa only [mul_comm] using h
  refine ⟨L, ?_⟩
  intro k q t I _ V _ P e _ E ht
  exact P.exists_bounded_face_regularity e E q hδ ht L hL'

end SingletonTransfer.Regularity.FacePartition
