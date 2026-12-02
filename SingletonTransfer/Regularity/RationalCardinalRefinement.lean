module

public import SingletonTransfer.Regularity.CardinalUniformFamilyRefinement
public import SingletonTransfer.Regularity.RationalUnaryRegularityBound

/-! Executable numerical bounds for captured actual face refinements. -/

@[expose] public section

namespace SingletonTransfer.Regularity

open scoped BigOperators
universe u v

def rationalFamilyRefinementBound (k t c b q : ℕ) (δ : ℚ) : ℕ :=
  max 1 (faceRefinementBound k q b (rationalEnergyStepCount ((c : ℚ)*t.choose k) (δ^4)))

def rationalHierarchyFaceRefinementBound (k t c q : ℕ) (a : ℕ → ℕ) (δ : ℚ) : ℕ :=
  rationalFamilyRefinementBound k t c
    (∏ j ∈ Finset.Icc 1 (k-1), a j^(k-1).choose j) q δ

attribute [local instance] Classical.propDecidable

namespace FacePartition

theorem rationalFamilyRefinementBound_spec (k t c b q : ℕ) {δ : ℚ} (hδ : 0 < δ) :
    let T := rationalFamilyRefinementBound k t c b q δ
    0 < T ∧ b ≤ T ∧
      ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (P : FacePartition k I V), (∀ X, P.size X ≤ b) →
          ∀ E : Fin c → ∀ e : Face k I, Finset (LocalVertices V e.val),
            ∃ A : FacePartition k I V, A.Refines P ∧
              (∀ X, A.size X ≤ T) ∧
              ∀ j e, A.badMass e (E j e) q (δ : ℝ) < (δ : ℝ) := by
  classical
  let M : ℚ := c*t.choose k
  let L := rationalEnergyStepCount M (δ^4)
  let B := faceRefinementBound k q b L
  refine ⟨Nat.zero_lt_one.trans_le (Nat.le_max_left _ _),?_,?_⟩
  · exact (le_faceRefinementBound k q b L).trans (Nat.le_max_right _ _)
  · intro I instI instOrder hI V instV instNonempty P hP E
    have hcapacity : (Fintype.card (Fin c) : ℝ)*Fintype.card (Face k I) ≤ (M : ℝ) := by
      simp only [M,Rat.cast_mul,Rat.cast_natCast,Fintype.card_fin,Face.card]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.choose_le_choose k hI)) (Nat.cast_nonneg c)
    have hL : (M : ℝ) < (δ : ℝ)^4*(L : ℝ) := by
      simpa only [Rat.cast_pow] using rationalEnergyStepCount_spec M (pow_pos hδ 4)
    obtain ⟨A,hAP,hsize,hgood⟩ := P.exists_bounded_family_face_regularity E
      (fun _ => q) (Rat.cast_pos.mpr hδ) hP L (hcapacity.trans_lt hL)
    refine ⟨A,hAP,?_,hgood⟩
    intro X
    have hsize' : A.size X ≤ B := by
      simpa only [scheduledFaceRefinementBound_const,B] using hsize X
    exact hsize'.trans (Nat.le_max_right _ _)

end FacePartition

namespace ComplexPartition

theorem rationalHierarchyFaceRefinementBound_spec (k t c q : ℕ) (a : ℕ → ℕ)
    {δ : ℚ} (hδ : 0 < δ) :
    let T := rationalHierarchyFaceRefinementBound k t c q a δ
    0 < T ∧
      ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (P : Labeling V (k-1) a)
          (f : ∀ e : Face k I, LocalVertices V e.val → Fin c),
          ∃ A : FacePartition k I V,
            A.Refines P.asFacePartition ∧ A.CapturesHierarchy P ∧
            (∀ X, A.size X ≤ T) ∧
            ∀ j e, A.badMass e (labelCell (f e) j) q (δ : ℝ) < (δ : ℝ) := by
  classical
  obtain ⟨hT,_,hbuild⟩ := FacePartition.rationalFamilyRefinementBound_spec.{u,v}
    k t c (∏ j ∈ Finset.Icc 1 (k-1), a j^(k-1).choose j) q hδ
  refine ⟨hT,?_⟩
  intro I instI instOrder hI V instV instNonempty P f
  obtain ⟨A,hAP,hsize,hgood⟩ := hbuild I hI V P.asFacePartition (asFacePartition_size_le P)
    (fun j e => labelCell (f e) j)
  refine ⟨A,hAP,hAP.capturesHierarchy,hsize,?_⟩
  intro j e
  convert hgood j e using 1
  apply congrArg (fun E : Finset (LocalVertices V e.val) => A.badMass e E q (δ : ℝ))
  ext x
  simp only [mem_labelCell]

end ComplexPartition
end SingletonTransfer.Regularity
