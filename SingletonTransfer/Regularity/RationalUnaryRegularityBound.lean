module

public import SingletonTransfer.Regularity.UnaryProductRegularity
public import Mathlib.Data.Rat.Floor

/-!
# Executable bounds for common unary product regularity

Rational input schedules give a wholly integer recurrence. The actual
partitions remain mathematical witnesses; their uniform complexity bound
is the value of the executable recurrence defined here.
-/

@[expose] public section

namespace SingletonTransfer.Regularity

def rationalEnergyStepCount (M ε : ℚ) : ℕ := ⌊M / ε⌋₊ + 1

theorem rationalEnergyStepCount_eq (M ε : ℚ) :
    rationalEnergyStepCount M ε = energyStepCount (M : ℝ) (ε : ℝ) := by
  unfold rationalEnergyStepCount energyStepCount
  rw [← Rat.cast_div]
  congr 1
  rw [← Int.floor_toNat, ← Int.floor_toNat, Rat.floor_cast]

theorem rationalEnergyStepCount_spec (M : ℚ) {ε : ℚ} (hε : 0 < ε) :
    (M : ℝ) < (ε : ℝ) * (rationalEnergyStepCount M ε : ℝ) := by
  rw [rationalEnergyStepCount_eq]
  exact energyStepCount_spec _ (Rat.cast_pos.mpr hε)

def rationalTwoScaleUnaryStepBound (d : ℕ) (δ : ℕ → ℚ) (M : ℚ) (t : ℕ) : ℕ :=
  Finset.univ.sup fun a : Fin (t + 1) =>
    faceRefinementBound d d t (rationalEnergyStepCount M (δ a.val ^ 4))

theorem rationalTwoScaleUnaryStepBound_eq (d : ℕ) (δ : ℕ → ℚ) (M : ℚ) (t : ℕ) :
    rationalTwoScaleUnaryStepBound d δ M t =
      twoScaleUnaryStepBound d (fun a => (δ a : ℝ)) (M : ℝ) t := by
  unfold rationalTwoScaleUnaryStepBound twoScaleUnaryStepBound
  simp only [rationalEnergyStepCount_eq, Rat.cast_pow]

def rationalUnaryRegularityBound (d c t₀ : ℕ) (δ : ℕ → ℚ) (ε : ℚ) : ℕ :=
  stabilizationBound (rationalTwoScaleUnaryStepBound d δ c) t₀
    (rationalEnergyStepCount c ε)

theorem rationalUnaryRegularityBound_ge (d c t₀ : ℕ) (δ : ℕ → ℚ) (ε : ℚ) :
    t₀ ≤ rationalUnaryRegularityBound d c t₀ δ ε :=
  le_stabilizationBound _ _ _

namespace UnaryPartition

universe u v

theorem rationalUnaryRegularityBound_spec (d c t₀ : ℕ)
    (δ : ℕ → ℚ) (hδ : ∀ t, 0 < δ t) {ε : ℚ} (hε : 0 < ε)
    (X : Type u) [Fintype X] [Nonempty X]
    (C : Type v) [Fintype C] (hC : Fintype.card C ≤ c)
    (P₀ : UnaryPartition X) (hP₀ : P₀.size ≤ t₀)
    (E : C → Finset (Fin d → X)) :
    ∃ P Q : UnaryPartition X, P.Refines P₀ ∧ Q.Refines P ∧
      (∀ j, Q.badMass (E j) (δ P.size : ℝ) < (δ P.size : ℝ)) ∧
      P.size ≤ rationalUnaryRegularityBound d c t₀ δ ε ∧
      Q.size ≤ rationalUnaryRegularityBound d c t₀ δ ε ∧
      Q.familyEnergy E - P.familyEnergy E ≤ (ε : ℝ) := by
  have h := P₀.exists_bounded_two_scale_regularity E
    (fun t => (δ t : ℝ)) (fun t => Rat.cast_pos.mpr (hδ t))
    (show (Fintype.card C : ℝ) ≤ (c : ℚ) by exact_mod_cast hC)
    hP₀ (ε : ℝ) (rationalEnergyStepCount c ε)
    (rationalEnergyStepCount_spec c hε)
  have heq : rationalUnaryRegularityBound d c t₀ δ ε =
      stabilizationBound (twoScaleUnaryStepBound d (fun t => (δ t : ℝ)) (c : ℚ)) t₀
        (rationalEnergyStepCount c ε) := by
    unfold rationalUnaryRegularityBound
    congr 1
    funext t
    exact rationalTwoScaleUnaryStepBound_eq d δ c t
  rw [heq]
  simpa only [Fintype.card_fin] using h

end UnaryPartition
end SingletonTransfer.Regularity
