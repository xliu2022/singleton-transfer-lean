module

public import SingletonTransfer.Regularity.HierarchyTwoScaleEnergy
public import SingletonTransfer.Regularity.HierarchyColourEnergy

/-!
# Exact hierarchy cells and energy under face-profile encoding

Encoding each codimension-one hierarchy profile as a face label preserves
the entire actual partition on every next-rank constituent. These identities
allow an actual raw face refinement to be tested against the energy of the
original hierarchy without changing the original source.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {k c t : ℕ} {a : ℕ → ℕ}

/-- Encoding every deletion-face profile preserves exactly the full actual
hierarchy profile on one next-rank face. -/
theorem asFacePartition_profile_eq_iff (P : Labeling V (k - 1) a)
    (hk : 0 < k) (e : Face k I) (x y : LocalVertices V e.val) :
    P.asFacePartition.profile e x = P.asFacePartition.profile e y ↔
      ofAssignment (P.restrict e.val) x = ofAssignment (P.restrict e.val) y := by
  constructor
  · intro h
    exact (FacePartition.asFacePartition_capturesHierarchy P).profile_factors hk e h
  · intro h
    have hlabels := (ofAssignment_restrict_eq_iff P e.val x y).mp h
    funext i
    apply (asFacePartition_label_eq_iff P (KGraph.faceTuple e.val e.property i) _ _).mpr
    apply (ofAssignment_restrict_eq_iff P _ _ _).mpr
    intro Y hY
    simpa only [restrict_restrict] using
      hlabels Y (hY.trans (KGraph.faceTuple_subset e.val e.property i))

/-- The actual encoded polyad containing a point is its original local
hierarchy-profile fibre. -/
theorem asFacePartition_cell_eq_fiber (P : Labeling V (k - 1) a)
    (hk : 0 < k) (e : Face k I) (x : LocalVertices V e.val) :
    P.asFacePartition.cell e (P.asFacePartition.profile e x) =
      fiber (P.restrict e.val) (ofAssignment (P.restrict e.val) x) := by
  ext y
  rw [FacePartition.mem_cell, mem_fiber]
  exact asFacePartition_profile_eq_iff P hk e y x

/-- Every nonempty coherent relation is one actual cell of the exact
codimension-one encoding. -/
theorem exists_asFacePartition_cell_eq_relation (P : Labeling V (k - 1) a)
    (hk : 0 < k) (e : Face k I) (p : Profile I (k - 1) a)
    (hp : (relation P p e.val).Nonempty) :
    ∃ z : P.asFacePartition.Profile e, P.asFacePartition.cell e z = relation P p e.val := by
  obtain ⟨x, hx⟩ := hp
  have hx' : ofAssignment (P.restrict e.val) x = restrictProfile p e.val := by
    apply (mem_fiber _ _ _).mp
    rwa [fiber_restrict_eq_relation]
  refine ⟨P.asFacePartition.profile e x, ?_⟩
  rw [asFacePartition_cell_eq_fiber P hk e x, hx', fiber_restrict_eq_relation]

/-- The exact encoding preserves every weighted partition energy. -/
theorem partitionEnergy_asFacePartition (P : Labeling V (k - 1) a)
    (hk : 0 < k) (e : Face k I) (μ F : LocalVertices V e.val → ℝ) :
    partitionEnergy μ (P.asFacePartition.profile e) F =
      partitionEnergy μ (ofAssignment (P.restrict e.val)) F := by
  have hfibers := asFacePartition_profile_eq_iff P hk e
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

/-- Raw family energy is exactly the original hierarchy's source energy. -/
theorem familyEnergy_asFacePartition (P : Labeling V (k - 1) a)
    (hk : 0 < k) (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    P.asFacePartition.familyEnergy (fun j e => labelCell (f e) j) =
      hierarchyColourEnergy P f := by
  simp only [familyEnergy, totalEnergy, hierarchyColourEnergy,
    partitionEnergy_asFacePartition P hk]

omit [∀ i, Nonempty (V i)] in
/-- The actual hierarchy obtained by absorbing a raw refinement has its
same family energy on the unchanged source. -/
theorem hierarchyColourEnergy_absorbFacePartition
    (P : Labeling V (k - 1) a) (A : FacePartition k I V)
    (ht : ∀ X, A.size X ≤ t) (hA : A.CapturesHierarchy P) (hk : 2 ≤ k)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) :
    hierarchyColourEnergy (P.absorbFacePartition A ht) f =
      A.familyEnergy (fun j e => labelCell (f e) j) := by
  simp only [hierarchyColourEnergy, familyEnergy, totalEnergy,
    partitionEnergy_absorbFacePartition P A ht hA hk]

end SingletonTransfer.Regularity.ComplexPartition
