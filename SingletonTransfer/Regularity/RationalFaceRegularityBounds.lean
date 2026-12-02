module

public import SingletonTransfer.Regularity.ComputableFiniteSchedules
public import SingletonTransfer.Regularity.RationalUnaryRegularityBound
public import SingletonTransfer.Regularity.HierarchyTwoScaleEnergy
public import SingletonTransfer.Regularity.CardinalUniformFamilyRefinement

/-! Exact executable rational versions of the actual face-regularity complexity recurrences. -/

@[expose] public section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w
variable {A : Type u} [Fintype A] [DecidableEq A]

def rationalTwoScaleStepBound (k : ℕ) (r : (A → ℕ) → (A → ℕ) → ℕ)
    (δ : (A → ℕ) → ℚ) (M : ℚ) (t : ℕ) : ℕ :=
  computableTestScheduleBound (fun a => computableScheduledFaceRefinementBound k (r a) t
    (rationalEnergyStepCount M (δ a^4))) t

theorem rationalTwoScaleStepBound_eq (k : ℕ) (r : (A → ℕ) → (A → ℕ) → ℕ)
    (δ : (A → ℕ) → ℚ) (M : ℚ) (t : ℕ) :
    rationalTwoScaleStepBound k r δ M t =
      twoScaleStepBound k r (fun a => (δ a : ℝ)) (M : ℝ) t := by
  unfold rationalTwoScaleStepBound twoScaleStepBound
  simp only [computableTestScheduleBound_eq,computableScheduledFaceRefinementBound_eq,
    rationalEnergyStepCount_eq,Rat.cast_pow]

def rationalHierarchyTwoScaleBound (k : ℕ) (I : Type u) [Fintype I] [DecidableEq I]
    (a : ℕ → ℕ) (c : ℕ)
    (r : (Face (k-1) I → ℕ) → (Face (k-1) I → ℕ) → ℕ)
    (δ : (Face (k-1) I → ℕ) → ℚ) (ζ : ℚ) : ℕ :=
  let b := ∏ j ∈ Finset.Icc 1 (k-1), a j ^ (k-1).choose j
  let M : ℚ := c*Fintype.card (Face k I)
  max 1 (stabilizationBound (rationalTwoScaleStepBound k r δ M) b
    (rationalEnergyStepCount M ζ))

namespace ComplexPartition

open PartiteComplex WeightedKernel Reduced.Sampling

theorem rationalHierarchyTwoScaleBound_spec (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ)
    (r : (Face (k-1) I → ℕ) → (Face (k-1) I → ℕ) → ℕ)
    (δ : (Face (k-1) I → ℕ) → ℚ) (hδ : ∀ b, 0 < δ b)
    {ζ : ℚ} (hζ : 0 < ζ) :
    ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (J : Type w) [Fintype J], Fintype.card J ≤ c →
      ∀ (P₀ : Labeling V (k-1) a)
        (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
        ∃ P Q : FacePartition k I V,
          P.CapturesHierarchy P₀ ∧ Q.CapturesHierarchy P₀ ∧ Q.Refines P ∧
          (∀ X, P.size X ≤ rationalHierarchyTwoScaleBound k I a c r δ ζ) ∧
          (∀ X, Q.size X ≤ rationalHierarchyTwoScaleBound k I a c r δ ζ) ∧
          (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size : ℝ) < (δ P.size : ℝ)) ∧
          Q.familyEnergy E - P.familyEnergy E ≤ (ζ : ℝ) := by
  classical
  let b := ∏ j ∈ Finset.Icc 1 (k-1), a j ^ (k-1).choose j
  let M : ℚ := c*Fintype.card (Face k I)
  let steps := rationalEnergyStepCount M ζ
  have heq : rationalHierarchyTwoScaleBound k I a c r δ ζ =
      max 1 (stabilizationBound (twoScaleStepBound k r (fun x => (δ x : ℝ)) (M : ℝ)) b steps) := by
    have hfun : rationalTwoScaleStepBound k r δ M =
        twoScaleStepBound k r (fun x => (δ x : ℝ)) (M : ℝ) :=
      funext (rationalTwoScaleStepBound_eq k r δ M)
    change max 1 (stabilizationBound (rationalTwoScaleStepBound k r δ M) b steps) = _
    rw [hfun]
  rw [heq]
  intro V instV instNonempty J instJ hJ P₀ E
  have hM : (Fintype.card J : ℝ)*Fintype.card (Face k I) ≤ (M : ℝ) := by
    dsimp only [M]
    push_cast
    exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) (Nat.cast_nonneg _)
  obtain ⟨P,Q,hP₀,hQP,hreg,hP,hQ,hgap⟩ :=
    P₀.asFacePartition.exists_bounded_two_scale_face_regularity E r
      (fun x => (δ x : ℝ)) (fun x => Rat.cast_pos.mpr (hδ x)) hM
      (fun X => asFacePartition_size_le P₀ X) (ζ : ℝ) steps (rationalEnergyStepCount_spec M hζ)
  exact ⟨P,Q,hP₀.capturesHierarchy,(hQP.trans hP₀).capturesHierarchy,hQP,
    fun X => (hP X).trans (le_max_right _ _),fun X => (hQ X).trans (le_max_right _ _),hreg,hgap⟩

end ComplexPartition
end SingletonTransfer.Regularity
