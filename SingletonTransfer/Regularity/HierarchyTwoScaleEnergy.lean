module

public import SingletonTransfer.Regularity.HierarchyHostRegularity

/-!
# Hierarchy-preserving two-scale regularization with the raw energy gap

The coarse and fine face partitions come from one application of the raw
two-scale regularity theorem. Both retain the complete initial hierarchy,
and their actual family-energy difference is kept in the conclusion.
The size bound precedes all vertex classes, the actual initial hierarchy,
and the actual family of relations. Arbitrary coarse/fine test schedules
and arbitrary positive coarse-size error schedules are allowed.

Absorption produces coherent hierarchies with exactly the same actual
polyad fibers and energies. Smaller-rank labels are retained. The replaced
layer is not asserted to be balanced or equitable.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex WeightedKernel Reduced.Sampling

universe u v w

attribute [local instance] Classical.propDecidable

section Transport

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k t : ℕ} {a : ℕ → ℕ}

/-- Absorbing a capturing face partition preserves the entire actual
partition energy, for any weights and any real-valued source function. -/
theorem partitionEnergy_absorbFacePartition
    (P₀ : Labeling V (k - 1) a) (P : FacePartition k I V)
    (ht : ∀ X, P.size X ≤ t) (hP : P.CapturesHierarchy P₀)
    (hk : 2 ≤ k) (e : Face k I)
    (μ F : LocalVertices V e.val → ℝ) :
    partitionEnergy μ (ofAssignment ((P₀.absorbFacePartition P ht).restrict e.val)) F =
      partitionEnergy μ (P.profile e) F := by
  have hfibers := ofAssignment_absorbFacePartition_eq_iff P₀ P ht hP hk e
  unfold partitionEnergy
  congr 1
  funext x
  simp only [conditionalAverage, cellAverage, cellTotal, cellMass, Palette.pushWeight,
    hfibers]
  apply congrArg₂ (fun x y : ℝ => x / y)
  all_goals
    apply Finset.sum_congr
    · ext y
      simp only [Finset.mem_filter]
    · intro y _
      rfl

end Transport

/-- Uniform hierarchy-capturing coarse/fine regularization retaining its
raw family-energy gap on the very same two actual face partitions. -/
theorem exists_hierarchy_two_scale_energy_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ)
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ b, 0 < δ b)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : Labeling V (k - 1) a)
          (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
          ∃ P Q : FacePartition k I V,
            P.CapturesHierarchy P₀ ∧ Q.CapturesHierarchy P₀ ∧ Q.Refines P ∧
            (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
            (∀ j e, Q.badMass e (E j e) (r P.size Q.size) (δ P.size) < δ P.size) ∧
            Q.familyEnergy E - P.familyEnergy E ≤ ζ := by
  let b := ∏ j ∈ Finset.Icc 1 (k - 1), a j ^ (k - 1).choose j
  let M : ℝ := (c : ℝ) * Fintype.card (Face k I)
  let steps := energyStepCount M ζ
  let bound := stabilizationBound (twoScaleStepBound k r δ M) b steps
  refine ⟨max 1 bound, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro V instV instNonempty J instJ hJ P₀ E
  have hM : (Fintype.card J : ℝ) * Fintype.card (Face k I) ≤ M :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hJ) (Nat.cast_nonneg _)
  obtain ⟨P, Q, hP₀, hQP, hreg, hP, hQ, hgap⟩ :=
    P₀.asFacePartition.exists_bounded_two_scale_face_regularity E r δ hδ hM
      (fun X => asFacePartition_size_le P₀ X) ζ steps (energyStepCount_spec M hζ)
  exact ⟨P, Q, hP₀.capturesHierarchy, (hQP.trans hP₀).capturesHierarchy, hQP,
    fun X => (hP X).trans (le_max_right _ _),
    fun X => (hQ X).trans (le_max_right _ _), hreg, hgap⟩

/-- The same uniform construction has actual absorbed hierarchy outputs.
Their smaller labels, containing fibers, weak irregular assignments, and
summed energies are retained explicitly; no equitability is assumed. -/
theorem exists_two_scale_host_hierarchy_energy_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ) (hk : 2 ≤ k)
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ b, 0 < δ b)
    {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type w) [Fintype J], Fintype.card J ≤ c →
        ∀ (P₀ : Labeling V (k - 1) a)
          (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
          ∃ (P Q : FacePartition k I V)
            (C D : Labeling V (k - 1) (absorbedAlphabet a k t)),
            (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧ Q.Refines P ∧
            C.Refines P₀ ∧ D.Refines C ∧
            (∀ X : ↥(completeFaces (I := I) (k - 1)), X.val.card < k - 1 →
              ∀ x, (C.label X x).val = (P₀.label X x).val ∧
                (D.label X x).val = (P₀.label X x).val) ∧
            (∀ e : Face k I, ∀ x : LocalVertices V e.val,
              fiber (C.restrict e.val) (ofAssignment (C.restrict e.val) x) =
                P.cell e (P.profile e x) ∧
              fiber (D.restrict e.val) (ofAssignment (D.restrict e.val) x) =
                Q.cell e (Q.profile e x)) ∧
            (∀ j e,
              ((irregularAssignments (ofAssignment (D.restrict e.val)) (E j e)
                (FacePartition.FaceTest (r P.size Q.size) e) (δ P.size)).card : ℝ) /
                  Fintype.card (LocalVertices V e.val) < δ P.size) ∧
            Q.familyEnergy E - P.familyEnergy E ≤ ζ ∧
            ((∑ j, ∑ e : Face k I,
                partitionEnergy (uniformWeight (LocalVertices V e.val))
                  (ofAssignment (D.restrict e.val)) (indicator (E j e))) -
              (∑ j, ∑ e : Face k I,
                partitionEnergy (uniformWeight (LocalVertices V e.val))
                  (ofAssignment (C.restrict e.val)) (indicator (E j e)))) ≤ ζ := by
  obtain ⟨t, ht, h⟩ := exists_hierarchy_two_scale_energy_bound.{u, v, w}
    k I a c r δ hδ hζ
  refine ⟨t, ht, ?_⟩
  intro V instV instNonempty J instJ hJ P₀ E
  obtain ⟨P, Q, hP₀, hQ₀, hQP, hP, hQ, hreg, hgap⟩ := h V J hJ P₀ E
  refine ⟨P, Q, P₀.absorbFacePartition P hP, P₀.absorbFacePartition Q hQ,
    hP, hQ, hQP, absorbFacePartition_refines P₀ P hP hP₀,
    absorbFacePartition_refines_absorbFacePartition P₀ P Q hP hQ hQP,
    ?_, ?_, ?_, hgap, ?_⟩
  · intro X hX x
    rw [label_absorbFacePartition_lower P₀ P hP X hX x,
      label_absorbFacePartition_lower P₀ Q hQ X hX x]
    exact ⟨rfl, rfl⟩
  · intro e x
    exact ⟨fiber_absorbFacePartition_eq_cell P₀ P hP hP₀ hk e x,
      fiber_absorbFacePartition_eq_cell P₀ Q hQ hQ₀ hk e x⟩
  · intro j e
    rw [irregularAssignments_absorbFacePartition P₀ Q hQ hQ₀ hk e,
      ← Q.badMass_eq_irregularAssignments_card_div]
    exact hreg j e
  · simpa only [partitionEnergy_absorbFacePartition P₀ Q hQ hQ₀ hk,
      partitionEnergy_absorbFacePartition P₀ P hP hP₀ hk,
      FacePartition.familyEnergy, FacePartition.totalEnergy, FacePartition.profileEnergy]
      using hgap

end SingletonTransfer.Regularity.ComplexPartition
