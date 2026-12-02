module

public import SingletonTransfer.Regularity.EnergyStabilization
public import SingletonTransfer.Regularity.FamilyFaceRegularity

/-!
# Bounded coarse/fine face regularization

The fine partition meets an arbitrary positive error prescribed by the
actual coarse size vector. The test count may depend on both size vectors.
Both partitions refine the prescribed initial partition, their sizes are
uniformly bounded before the host is chosen, and their family-energy gap
is small. Finite box maxima handle schedules without monotonicity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

/-- One more than the integer part of the available energy divided by the
required gain forces termination. -/
def energyStepCount (M ε : ℝ) : ℕ := ⌊M / ε⌋₊ + 1

theorem energyStepCount_pos (M ε : ℝ) : 0 < energyStepCount M ε :=
  Nat.succ_pos _

theorem energyStepCount_spec (M : ℝ) {ε : ℝ} (hε : 0 < ε) :
    M < ε * (energyStepCount M ε : ℝ) := by
  have h := Nat.lt_floor_add_one (M / ε)
  have h' : M / ε < (energyStepCount M ε : ℝ) := by
    simpa only [energyStepCount, Nat.cast_add, Nat.cast_one] using h
  simpa only [mul_comm] using (div_lt_iff₀ hε).mp h'

variable {A : Type u} [Fintype A]

/-- A uniform bound for one fine regularization, over every possible
coarse size vector in the current finite box. -/
def twoScaleStepBound (k : ℕ) (r : (A → ℕ) → (A → ℕ) → ℕ)
    (δ : (A → ℕ) → ℝ) (M : ℝ) (t : ℕ) : ℕ :=
  testScheduleBound (fun a => scheduledFaceRefinementBound k (r a) t
    (energyStepCount M (δ a ^ 4))) t

theorem scheduled_bound_le_twoScaleStepBound (k : ℕ)
    (r : (A → ℕ) → (A → ℕ) → ℕ) (δ : (A → ℕ) → ℝ) (M : ℝ)
    (a : A → ℕ) {t : ℕ} (ha : ∀ i, a i ≤ t) :
    scheduledFaceRefinementBound k (r a) t (energyStepCount M (δ a ^ 4)) ≤
      twoScaleStepBound k r δ M t :=
  testSchedule_le (fun b => scheduledFaceRefinementBound k (r b) t
    (energyStepCount M (δ b ^ 4))) a ha

theorem le_twoScaleStepBound (k : ℕ) (r : (A → ℕ) → (A → ℕ) → ℕ)
    (δ : (A → ℕ) → ℝ) (M : ℝ) (t : ℕ) :
    t ≤ twoScaleStepBound k r δ M t :=
  (le_scheduledFaceRefinementBound k (r (fun _ => 0)) t _).trans
    (scheduled_bound_le_twoScaleStepBound k r δ M (fun _ => 0) (fun _ => Nat.zero_le t))

namespace FacePartition

attribute [local instance] Classical.propDecidable

section FixedHost

variable {k : ℕ} {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
  {J : Type w} [Fintype J]

/-- Actual coarse/fine regularization with explicit outer and inner bounds.
Every member of the finite edge-set family uses the same two partitions. -/
theorem exists_bounded_two_scale_face_regularity (P₀ : FacePartition k I V)
    (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val))
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ a, 0 < δ a)
    {M : ℝ} (hM : (Fintype.card J : ℝ) * Fintype.card (Face k I) ≤ M)
    {t : ℕ} (ht : ∀ X, P₀.size X ≤ t) (ε : ℝ) (L : ℕ)
    (hL : M < ε * (L : ℝ)) :
    ∃ P Q : FacePartition k I V, P.Refines P₀ ∧ Q.Refines P ∧
      (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size) ∧
      (∀ X, P.size X ≤ stabilizationBound (twoScaleStepBound k r δ M) t L) ∧
      (∀ X, Q.size X ≤ stabilizationBound (twoScaleStepBound k r δ M) t L) ∧
      Q.familyEnergy E - P.familyEnergy E ≤ ε := by
  apply exists_bounded_stable_pair FacePartition.size (fun P => P.familyEnergy E)
    Refines (fun P Q => ∀ j e,
      Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size)
    Refines.refl (fun hRQ hQP => hRQ.trans hQP)
    (fun P => ⟨P.familyEnergy_nonneg E, (P.familyEnergy_le_card E).trans hM⟩)
    (twoScaleStepBound k r δ M) ?_ P₀ ht ε L hL
  intro P b hb
  obtain ⟨Q, hQP, hQsize, hgood⟩ := P.exists_bounded_family_face_regularity
    E (r P.size) (hδ P.size) hb (energyStepCount M (δ P.size ^ 4))
    (hM.trans_lt (energyStepCount_spec M (pow_pos (hδ P.size) 4)))
  exact ⟨Q, hQP, hgood, fun X => (hQsize X).trans
    (scheduled_bound_le_twoScaleStepBound k r δ M P.size hb)⟩

end FixedHost

/-- The size bound precedes all cluster orders and actual edge sets.
The error is evaluated at the output coarse partition; the test count may
also depend on the output fine partition. -/
theorem exists_two_scale_face_regularity_bound (k m c t₀ : ℕ)
    (r : (Face (k - 1) (Fin m) → ℕ) → (Face (k - 1) (Fin m) → ℕ) → ℕ)
    (δ : (Face (k - 1) (Fin m) → ℕ) → ℝ) (hδ : ∀ a, 0 < δ a)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, t₀ ≤ t ∧
      ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : FacePartition k (Fin m) V), (∀ X, P₀.size X ≤ t₀) →
        ∀ (E : J → ∀ e : Face k (Fin m), Finset (LocalVertices V e.val)),
        ∃ P Q : FacePartition k (Fin m) V, P.Refines P₀ ∧ Q.Refines P ∧
          (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size) ∧
          (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
          Q.familyEnergy E - P.familyEnergy E ≤ ε := by
  let M : ℝ := (c : ℝ) * m.choose k
  let L := energyStepCount M ε
  refine ⟨stabilizationBound (twoScaleStepBound k r δ M) t₀ L,
    le_stabilizationBound _ t₀ L, ?_⟩
  intro V _ _ J _ hJ P₀ hP₀ E
  apply P₀.exists_bounded_two_scale_face_regularity E r δ hδ
    (M := M) ?_ hP₀ ε L (energyStepCount_spec M hε)
  have hJ' : (Fintype.card J : ℝ) ≤ c := by exact_mod_cast hJ
  have hface : Fintype.card (Face k (Fin m)) = m.choose k := by
    simp only [Face.card, Fintype.card_fin]
  rw [hface]
  exact mul_le_mul_of_nonneg_right hJ' (Nat.cast_nonneg _)

end FacePartition

end SingletonTransfer.Regularity
