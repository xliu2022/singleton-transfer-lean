module

public import SingletonTransfer.Regularity.UnaryProductRegularityStep
public import SingletonTransfer.Regularity.TwoScaleFaceRegularity

/-!
# Bounded coarse/fine rectangle regularity on a common vertex partition

Every relation uses the same actual unary partition. The fine relative
rectangle error is evaluated at the coarse number of cells, while a fixed
small family-energy gap is retained between the two scales. All bounds
precede the finite vertex set and the relations. This quantifier order
supports finite-domain satisfiability tests without a circular choice of
counting error after the template has been bounded.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

namespace UnaryPartition

variable {X : Type u} {J : Type v} {C : Type w}
  [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J] [Fintype C]

/-- Each failed rectangle regularization pays a full fourth-power gain
in the common family potential. -/
theorem exists_family_refinement_or_energy (P : UnaryPartition X)
    (E : C → Finset (J → X)) {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : P.size ≤ t) (n : ℕ) :
    ∃ Q : UnaryPartition X, Q.Refines P ∧
      Q.size ≤ faceRefinementBound (Fintype.card J) (Fintype.card J) t n ∧
      ((∀ c, Q.badMass (E c) δ < δ) ∨ δ ^ 4 * (n : ℝ) ≤ Q.familyEnergy E) := by
  induction n with
  | zero =>
    refine ⟨P, Refines.refl P, ht, Or.inr ?_⟩
    simpa only [Nat.cast_zero, mul_zero] using P.familyEnergy_nonneg E
  | succ n ih =>
    obtain ⟨Q, hQP, hsize, hout⟩ := ih
    by_cases hgood : ∀ c, Q.badMass (E c) δ < δ
    · exact ⟨Q, hQP, hsize.trans (faceRefinementBound_le_succ _ _ _ _), Or.inl hgood⟩
    · have henergy := hout.resolve_left hgood
      obtain ⟨c, hc⟩ := not_forall.mp hgood
      obtain ⟨R, hRQ, hRsize, hstep⟩ := Q.exists_regularity_step (E c) hδ (le_of_not_gt hc)
      refine ⟨R, hRQ.trans hQP, ?_, Or.inr ?_⟩
      · rw [faceRefinementBound_succ]
        refine hRsize.trans (Nat.mul_le_mul hsize ?_)
        apply Nat.pow_le_pow_right (by decide : 1 ≤ (2 : ℕ))
        exact Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hsize (Fintype.card J))
      · have htotal := hRQ.familyEnergy_increment_of_profile E c hstep
        rw [Nat.cast_add, Nat.cast_one]
        nlinarith only [henergy, htotal]

/-- One actual unary refinement regularizes the whole finite family. -/
theorem exists_bounded_family_regularity (P : UnaryPartition X)
    (E : C → Finset (J → X)) {δ : ℝ} (hδ : 0 < δ)
    {t : ℕ} (ht : P.size ≤ t) (L : ℕ)
    (hL : (Fintype.card C : ℝ) < δ ^ 4 * (L : ℝ)) :
    ∃ Q : UnaryPartition X, Q.Refines P ∧
      Q.size ≤ faceRefinementBound (Fintype.card J) (Fintype.card J) t L ∧
      ∀ c, Q.badMass (E c) δ < δ := by
  obtain ⟨Q, hQP, hsize, hgood | henergy⟩ :=
    P.exists_family_refinement_or_energy E hδ ht L
  · exact ⟨Q, hQP, hsize, hgood⟩
  · exact (not_lt_of_ge (henergy.trans (Q.familyEnergy_le_card E)) hL).elim

end UnaryPartition

/-- A finite envelope supports completely arbitrary coarse-size error schedules. -/
def twoScaleUnaryStepBound (d : ℕ) (δ : ℕ → ℝ) (M : ℝ) (t : ℕ) : ℕ :=
  Finset.univ.sup fun a : Fin (t + 1) =>
    faceRefinementBound d d t (energyStepCount M (δ a.val ^ 4))

theorem unary_fine_bound_le_twoScaleStepBound (d : ℕ) (δ : ℕ → ℝ) (M : ℝ)
    {a t : ℕ} (ha : a ≤ t) :
    faceRefinementBound d d t (energyStepCount M (δ a ^ 4)) ≤
      twoScaleUnaryStepBound d δ M t := by
  let b : Fin (t + 1) := ⟨a, Nat.lt_succ_of_le ha⟩
  exact Finset.le_sup (f := fun b : Fin (t + 1) =>
    faceRefinementBound d d t (energyStepCount M (δ b.val ^ 4)))
    (Finset.mem_univ b)

namespace UnaryPartition

variable {X : Type u} {J : Type v} {C : Type w}
  [Fintype X] [Nonempty X] [Fintype J] [DecidableEq J] [Fintype C]

/-- The actual two-scale product partition, retaining the exact family
energy gap and the initial unary information. -/
theorem exists_bounded_two_scale_regularity (P₀ : UnaryPartition X)
    (E : C → Finset (J → X)) (δ : ℕ → ℝ) (hδ : ∀ t, 0 < δ t)
    {M : ℝ} (hM : (Fintype.card C : ℝ) ≤ M)
    {t : ℕ} (ht : P₀.size ≤ t) (ε : ℝ) (L : ℕ) (hL : M < ε * (L : ℝ)) :
    ∃ P Q : UnaryPartition X, P.Refines P₀ ∧ Q.Refines P ∧
      (∀ c, Q.badMass (E c) (δ P.size) < δ P.size) ∧
      P.size ≤ stabilizationBound (twoScaleUnaryStepBound (Fintype.card J) δ M) t L ∧
      Q.size ≤ stabilizationBound (twoScaleUnaryStepBound (Fintype.card J) δ M) t L ∧
      Q.familyEnergy E - P.familyEnergy E ≤ ε := by
  have hstep (P : UnaryPartition X) (b : ℕ) (hb : ∀ _ : Unit, P.size ≤ b) :
      ∃ Q : UnaryPartition X, Q.Refines P ∧
        (∀ c, Q.badMass (E c) (δ P.size) < δ P.size) ∧
        ∀ _ : Unit, Q.size ≤ twoScaleUnaryStepBound (Fintype.card J) δ M b := by
    obtain ⟨Q, hQP, hQsize, hgood⟩ := P.exists_bounded_family_regularity E (hδ P.size)
      (hb ()) (energyStepCount M (δ P.size ^ 4))
      (hM.trans_lt (energyStepCount_spec M (pow_pos (hδ P.size) 4)))
    exact ⟨Q, hQP, hgood, fun _ => hQsize.trans
      (unary_fine_bound_le_twoScaleStepBound _ δ M (hb ()))⟩
  obtain ⟨P, Q, hP, hQP, hreg, hsizeP, hsizeQ, hgap⟩ :=
    exists_bounded_stable_pair (fun P : UnaryPartition X => fun _ : Unit => P.size)
      (fun P => P.familyEnergy E) Refines
      (fun P Q => ∀ c, Q.badMass (E c) (δ P.size) < δ P.size)
      Refines.refl (fun hRQ hQP => hRQ.trans hQP)
      (fun P => ⟨P.familyEnergy_nonneg E, (P.familyEnergy_le_card E).trans hM⟩)
      (twoScaleUnaryStepBound (Fintype.card J) δ M) hstep
      P₀ (fun _ => ht) ε L hL
  exact ⟨P, Q, hP, hQP, hreg, hsizeP (), hsizeQ (), hgap⟩

/-- The cell bound is fixed before the original vertices and relations. -/
theorem exists_two_scale_regularity_bound (d c t₀ : ℕ)
    (δ : ℕ → ℝ) (hδ : ∀ t, 0 < δ t) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, t₀ ≤ t ∧
      ∀ (X : Type u) [Fintype X] [Nonempty X]
        (C : Type w) [Fintype C], Fintype.card C ≤ c →
        ∀ (P₀ : UnaryPartition X), P₀.size ≤ t₀ →
          ∀ E : C → Finset (Fin d → X),
            ∃ P Q : UnaryPartition X, P.Refines P₀ ∧ Q.Refines P ∧
              (∀ j, Q.badMass (E j) (δ P.size) < δ P.size) ∧
              P.size ≤ t ∧ Q.size ≤ t ∧ Q.familyEnergy E - P.familyEnergy E ≤ ε := by
  let L := energyStepCount (c : ℝ) ε
  refine ⟨stabilizationBound (twoScaleUnaryStepBound d δ (c : ℝ)) t₀ L,
    le_stabilizationBound _ _ _, ?_⟩
  intro X _ _ C _ hC P₀ hP₀ E
  simpa only [Fintype.card_fin] using
    P₀.exists_bounded_two_scale_regularity E δ hδ (Nat.cast_le.mpr hC) hP₀ ε L
      (energyStepCount_spec (c : ℝ) hε)

end UnaryPartition
end SingletonTransfer.Regularity
