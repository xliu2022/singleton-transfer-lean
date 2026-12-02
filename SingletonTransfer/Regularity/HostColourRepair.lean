module

public import SingletonTransfer.Regularity.CellRegularization
public import SingletonTransfer.Regularity.HierarchyHostRegularity
public import SingletonTransfer.Regularity.RefinedBoundaryRegularity

/-!
# Repairing source colours on actual hierarchy boundaries

One bounded face regularization remembers the entire prescribed hierarchy.
Recolouring its exceptional polyads makes every source colour regular at its
actual density on every boundary of the absorbed hierarchy. The actual edit
cost is bounded by the sum of the per-colour exceptional masses.

The refined codimension-one layer need not be equitable. This construction
produces its source-colour regularity and compatibility, not the subsequent
equitable approximation of that layer.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

section Filter

variable {X : Type u} [Fintype X] [DecidableEq X] {C : Type v} [DecidableEq C]

/-- Restriction to an ambient set preserves a colour's actual-density
regularity and gives precisely the filtered source cell used by splitting. -/
theorem regularOn_filter_colour_of_regularOn
    (f : X → C) (c : C) (Ω : Finset X) (test : Finset X → Prop) (δ : ℝ)
    (hreg : RegularOn (labelCell f c) Ω test
      (relativeDensity (labelCell f c) Ω) δ) :
    RegularOn (Ω.filter (fun x => f x = c)) Ω test
      (relativeDensity (Ω.filter (fun x => f x = c)) Ω) δ := by
  have hfilter : Ω.filter (fun x => f x = c) = labelCell f c ∩ Ω := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_inter, mem_labelCell]
    exact and_comm
  rw [hfilter]
  have hd : relativeDensity (labelCell f c ∩ Ω) Ω =
      relativeDensity (labelCell f c) Ω := by
    simp only [relativeDensity, Finset.inter_assoc, Finset.inter_self]
  rw [hd]
  exact regularOn_inter_ambient_iff.mpr hreg

end Filter

namespace ComplexPartition

open PartiteComplex

section FixedHierarchy

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {k t c : ℕ} {a : ℕ → ℕ}

/-- Every local profile, including an empty one, has regular repaired source
colours on its actual absorbed hierarchy boundary. -/
theorem regularOn_repaired_colour_absorbed_fiber
    (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    (q : ℕ) {δ : ℝ} (hδ : 0 < δ) (e : Face k I)
    (p : Profile e.val (k - 1) (absorbedAlphabet a k t)) (j : Fin c) :
    RegularOn
      ((fiber ((P.absorbFacePartition Q ht).restrict e.val) p).filter
        (fun x => Q.repairCellLabels f (fun _ => c₀) q δ e x = j))
      (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)
      (FacePartition.FaceTest q e)
      (relativeDensity
        ((fiber ((P.absorbFacePartition Q ht).restrict e.val) p).filter
          (fun x => Q.repairCellLabels f (fun _ => c₀) q δ e x = j))
        (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)) δ := by
  have hD : (fun x y : LocalVertices V e.val => Fintype.decidablePiFintype x y) =
      (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
  have hreg : RegularOn (labelCell (Q.repairCellLabels f (fun _ => c₀) q δ e) j)
      (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)
      (FacePartition.FaceTest q e)
      (relativeDensity (labelCell (Q.repairCellLabels f (fun _ => c₀) q δ e) j)
        (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)) δ := by
    by_cases hp : (fiber ((P.absorbFacePartition Q ht).restrict e.val) p).Nonempty
    · obtain ⟨z, hz⟩ := exists_cell_eq_fiber_absorbFacePartition P Q ht hQ hk e p hp
      rw [hz]
      exact Q.regularOn_repairCellLabels f (fun _ => c₀) q hδ e j z
    · have hemp := Finset.not_nonempty_iff_eq_empty.mp hp
      rw [hemp]
      intro B _ hB _
      have hBempty : B = ∅ := Finset.subset_empty.mp hB
      simp only [hBempty, relativeDensity_empty, sub_self, abs_zero]
      exact hδ.le
  simpa only [hD] using regularOn_filter_colour_of_regularOn
    (Q.repairCellLabels f (fun _ => c₀) q δ e) j
    (fiber ((P.absorbFacePartition Q ht).restrict e.val) p)
    (FacePartition.FaceTest q e) δ hreg

/-- The same regularity is expressed using global coherent profile relations,
which are the actual lower boundaries accepted by rank approximation. -/
theorem regularOn_repaired_colour_absorbed_relation
    (P : Labeling V (k - 1) a) (Q : FacePartition k I V)
    (ht : ∀ X, Q.size X ≤ t) (hQ : Q.CapturesHierarchy P) (hk : 2 ≤ k)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    (q : ℕ) {δ : ℝ} (hδ : 0 < δ) (e : Face k I)
    (p : Profile I (k - 1) (absorbedAlphabet a k t)) (j : Fin c) :
    RegularOn
      ((relation (P.absorbFacePartition Q ht) p e.val).filter
        (fun x => Q.repairCellLabels f (fun _ => c₀) q δ e x = j))
      (relation (P.absorbFacePartition Q ht) p e.val)
      (FacePartition.FaceTest q e)
      (relativeDensity
        ((relation (P.absorbFacePartition Q ht) p e.val).filter
          (fun x => Q.repairCellLabels f (fun _ => c₀) q δ e x = j))
        (relation (P.absorbFacePartition Q ht) p e.val)) δ := by
  simpa only [fiber_restrict_eq_relation] using
    regularOn_repaired_colour_absorbed_fiber P Q ht hQ hk f c₀ q hδ e
      (restrictProfile p e.val) j

end FixedHierarchy

/-- A uniform bounded hierarchy and actual recolouring make all source
colours regular on all its actual boundaries. Smaller old labels are
retained exactly; the actual cost on each face is at most `c * δ` of its
assignment space. No source regularity or equitability is assumed. -/
theorem exists_host_colour_repair_bound (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ) (hk : 2 ≤ k) (hc : 0 < c)
    (r : (Face (k - 1) I → ℕ) → ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P : Labeling V (k - 1) a)
        (f : ∀ e : Face k I, LocalVertices V e.val → Fin c),
        ∃ (Q : FacePartition k I V)
          (R : Labeling V (k - 1) (absorbedAlphabet a k t))
          (g : ∀ e : Face k I, LocalVertices V e.val → Fin c),
          Q.CapturesHierarchy P ∧ (∀ X, Q.size X ≤ t) ∧ R.Refines P ∧
          (∀ X : ↥(completeFaces (I := I) (k - 1)), X.val.card < k - 1 →
            ∀ x, (R.label X x).val = (P.label X x).val) ∧
          (∀ e : Face k I, ∀ x : LocalVertices V e.val,
            fiber (R.restrict e.val) (ofAssignment (R.restrict e.val) x) =
              Q.cell e (Q.profile e x)) ∧
          (∀ e p j,
            RegularOn ((relation R p e.val).filter (fun x => g e x = j))
              (relation R p e.val) (FacePartition.FaceTest (r Q.size) e)
              (relativeDensity ((relation R p e.val).filter (fun x => g e x = j))
                (relation R p e.val)) δ) ∧
          (∀ e, ((Finset.univ.filter (fun x => g e x ≠ f e x)).card : ℝ) ≤
            (c : ℝ) * δ * Fintype.card (LocalVertices V e.val)) := by
  obtain ⟨t, ht, h⟩ := exists_hierarchy_face_regularity_bound.{u, v, 0}
    k I a c r hδ
  refine ⟨t, ht, ?_⟩
  intro V instV instNonempty P f
  obtain ⟨Q, hQ, hsize, hgood⟩ :=
    h V (Fin c) (by simp only [Fintype.card_fin, le_refl]) P
      (fun j e => labelCell (f e) j)
  let c₀ : Fin c := ⟨0, hc⟩
  refine ⟨Q, P.absorbFacePartition Q hsize,
    Q.repairCellLabels f (fun _ => c₀) (r Q.size) δ,
    hQ, hsize, absorbFacePartition_refines P Q hsize hQ, ?_, ?_, ?_, ?_⟩
  · intro X hX x
    rw [label_absorbFacePartition_lower P Q hsize X hX x]
    rfl
  · exact fun e x => fiber_absorbFacePartition_eq_cell P Q hsize hQ hk e x
  · exact fun e p j =>
      regularOn_repaired_colour_absorbed_relation P Q hsize hQ hk f c₀
        (r Q.size) hδ e p j
  · intro e
    refine (Q.repairCellLabels_change_le f (fun _ => c₀) (r Q.size) δ e).trans ?_
    calc
      _ ≤ ∑ _j : Fin c, δ * (Fintype.card (LocalVertices V e.val) : ℝ) := by
        apply Finset.sum_le_sum
        intro j _
        exact (Q.badMass_lt_iff_irregularMass_lt e (labelCell (f e) j)
          (r Q.size) δ).mp (hgood j e) |>.le
      _ = (c : ℝ) * δ * Fintype.card (LocalVertices V e.val) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          nsmul_eq_mul, mul_assoc]

/-- Source-colour regularity and the total normalized edit budget can be
specified independently before every actual host and initial hierarchy.
The test count is still evaluated at the actual output face-size vector. -/
theorem exists_host_colour_repair_with_total_budget (k : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (a : ℕ → ℕ) (c : ℕ) (hk : 2 ≤ k) (hc : 0 < c)
    (r : (Face (k - 1) I → ℕ) → ℕ) {ε ν : ℝ} (hε : 0 < ε) (hν : 0 < ν) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P : Labeling V (k - 1) a)
        (f : ∀ e : Face k I, LocalVertices V e.val → Fin c),
        ∃ (Q : FacePartition k I V)
          (R : Labeling V (k - 1) (absorbedAlphabet a k t))
          (g : ∀ e : Face k I, LocalVertices V e.val → Fin c),
          Q.CapturesHierarchy P ∧ (∀ X, Q.size X ≤ t) ∧ R.Refines P ∧
          (∀ X : ↥(completeFaces (I := I) (k - 1)), X.val.card < k - 1 →
            ∀ x, (R.label X x).val = (P.label X x).val) ∧
          (∀ e : Face k I, ∀ x : LocalVertices V e.val,
            fiber (R.restrict e.val) (ofAssignment (R.restrict e.val) x) =
              Q.cell e (Q.profile e x)) ∧
          (∀ e p j,
            RegularOn ((relation R p e.val).filter (fun x => g e x = j))
              (relation R p e.val) (FacePartition.FaceTest (r Q.size) e)
              (relativeDensity ((relation R p e.val).filter (fun x => g e x = j))
                (relation R p e.val)) ε) ∧
          (∑ e : Face k I,
            ((Finset.univ.filter (fun x => g e x ≠ f e x)).card : ℝ) /
              Fintype.card (LocalVertices V e.val)) ≤ ν := by
  let δ : ℝ := min ε (ν / ((c : ℝ) * Fintype.card (Face k I) + 1))
  have hden : 0 < (c : ℝ) * Fintype.card (Face k I) + 1 := by positivity
  have hδ : 0 < δ := lt_min hε (div_pos hν hden)
  have hδε : δ ≤ ε := min_le_left _ _
  have hbudget : (c : ℝ) * Fintype.card (Face k I) * δ ≤ ν := by
    have hδden : δ * ((c : ℝ) * Fintype.card (Face k I) + 1) ≤ ν :=
      (le_div_iff₀ hden).mp (min_le_right _ _)
    nlinarith
  obtain ⟨t, ht, h⟩ := exists_host_colour_repair_bound.{u, v} k I a c hk hc r hδ
  refine ⟨t, ht, ?_⟩
  intro V instV instNonempty P f
  obtain ⟨Q, R, g, hQ, hsize, hRP, hlower, hfiber, hreg, hedit⟩ := h V P f
  refine ⟨Q, R, g, hQ, hsize, hRP, hlower, hfiber,
    fun e p j => (hreg e p j).mono_error hδε, ?_⟩
  calc
    _ ≤ ∑ _e : Face k I, (c : ℝ) * δ := by
      apply Finset.sum_le_sum
      intro e _
      exact (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr (hedit e)
    _ = (c : ℝ) * Fintype.card (Face k I) * δ := by
      simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      ring
    _ ≤ ν := hbudget

end ComplexPartition
end SingletonTransfer.Regularity
