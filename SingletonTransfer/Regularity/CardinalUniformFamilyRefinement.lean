module

public import SingletonTransfer.Regularity.HierarchyFaceRegularity

/-!
# Numerical bounds for an actual common face refinement

At a fixed positive test count the family-energy capacity is bounded by
the number of colours and a numerical upper bound for the index count.
The resulting actual refinement bound therefore precedes the index type,
the vertex classes, and all source colours.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

namespace FacePartition

/-- The actual common refinement is bounded before choosing any finite
ordered index type of the prescribed maximum cardinality. -/
theorem exists_cardinal_uniform_family_refinement_bound
    (k t c b q : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧ b ≤ T ∧
      ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (P : FacePartition k I V), (∀ X, P.size X ≤ b) →
          ∀ E : Fin c → ∀ e : Face k I, Finset (LocalVertices V e.val),
            ∃ A : FacePartition k I V, A.Refines P ∧
              (∀ X, A.size X ≤ T) ∧
              ∀ j e, A.badMass e (E j e) q δ < δ := by
  let capacity : ℝ := (c : ℝ) * t.choose k
  let L := energyStepCount capacity (δ ^ 4)
  let B := faceRefinementBound k q b L
  refine ⟨max 1 B, Nat.zero_lt_one.trans_le (Nat.le_max_left _ _), ?_, ?_⟩
  · exact (le_faceRefinementBound k q b L).trans (Nat.le_max_right _ _)
  · intro I instI instOrder hI V instV instNonempty P hP E
    have hcapacity : (Fintype.card (Fin c) : ℝ) * Fintype.card (Face k I) ≤ capacity := by
      simp only [Fintype.card_fin, Face.card]
      exact mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (Nat.choose_le_choose k hI)) (Nat.cast_nonneg c)
    obtain ⟨A, hAP, hsize, hgood⟩ :=
      P.exists_bounded_family_face_regularity E (fun _ => q) hδ hP L
        (hcapacity.trans_lt (energyStepCount_spec capacity (pow_pos hδ 4)))
    refine ⟨A, hAP, ?_, hgood⟩
    intro X
    have hsize' : A.size X ≤ B := by
      simpa only [scheduledFaceRefinementBound_const, B] using hsize X
    exact hsize'.trans (Nat.le_max_right _ _)

end FacePartition

namespace ComplexPartition

/-- A numerical actual refinement can retain every label in a supplied
hierarchy while regularizing arbitrary original source colours. -/
theorem exists_cardinal_uniform_hierarchy_face_refinement_bound
    (k t c q : ℕ) (a : ℕ → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ T : ℕ, 0 < T ∧
      ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
          (P : Labeling V (k - 1) a)
          (f : ∀ e : Face k I, LocalVertices V e.val → Fin c),
          ∃ A : FacePartition k I V,
            A.Refines P.asFacePartition ∧ A.CapturesHierarchy P ∧
            (∀ X, A.size X ≤ T) ∧
            ∀ j e, A.badMass e (labelCell (f e) j) q δ < δ := by
  obtain ⟨T, hT, _hb, hbuild⟩ :=
    FacePartition.exists_cardinal_uniform_family_refinement_bound.{u, v}
      k t c (∏ j ∈ Finset.Icc 1 (k - 1), a j ^ (k - 1).choose j) q hδ
  refine ⟨T, hT, ?_⟩
  intro I instI instOrder hI V instV instNonempty P f
  obtain ⟨A, hAP, hsize, hgood⟩ :=
    hbuild I hI V P.asFacePartition (asFacePartition_size_le P)
      (fun j e => labelCell (f e) j)
  exact ⟨A, hAP, hAP.capturesHierarchy, hsize, hgood⟩

end ComplexPartition
end SingletonTransfer.Regularity
