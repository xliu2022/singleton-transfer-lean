module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic.Linarith

/-!
# Positive-measure classes of measurable partial equivalence relations

For an everywhere symmetric and transitive measurable relation, the relation is
almost everywhere the union of squares of countably many disjoint measurable
positive-measure classes. Points whose row has measure zero contribute no mass.
No reflexivity or atomlessness assumption is needed.

This lemma applies immediately to an everywhere nonnegative symmetric kernel
satisfying the quasi-triangle bound. Passing from an a.e. transitive relation to
this everywhere hypothesis remains a separate issue.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Set

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

private def relationRow (R : X → X → Prop) (x : X) : Set X := {y | R x y}

omit [MeasurableSpace X] in
private theorem relationRow_square {R : X → X → Prop}
    (hsym : ∀ x y, R x y ↔ R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    {x y z : X} (hy : y ∈ relationRow R x) (hz : z ∈ relationRow R x) : R y z :=
  htrans y x z ((hsym x y).mp hy) hz

omit [MeasurableSpace X] in
private theorem relationRow_eq_of_inter_nonempty {R : X → X → Prop}
    (hsym : ∀ x y, R x y ↔ R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z)
    {x y : X} (h : (relationRow R x ∩ relationRow R y).Nonempty) :
    relationRow R x = relationRow R y := by
  obtain ⟨z, hxz, hyz⟩ := h
  have hxy : R x y := htrans x z y hxz ((hsym y z).mp hyz)
  ext a
  constructor
  · intro hxa
    exact htrans y x a ((hsym x y).mp hxy) hxa
  · intro hya
    exact htrans x y a hxy hya

/-- Measurable partial equivalence relations split into countably many positive
blocks, up to product measure zero. The conclusion is given in nested a.e. form. -/
theorem exists_countable_classes_of_transitive [SFinite μ]
    (R : X → X → Prop)
    (hR : MeasurableSet {p : X × X | R p.1 p.2})
    (hsym : ∀ x y, R x y ↔ R y x)
    (htrans : ∀ x y z, R x y → R y z → R x z) :
    ∃ C : Set (Set X), C.Countable ∧
      (∀ s ∈ C, MeasurableSet s ∧ 0 < μ s) ∧
      (∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint s t) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, R x y ↔ ∃ s ∈ C, x ∈ s ∧ y ∈ s) := by
  classical
  let C : Set (Set X) := {s | ∃ x, s = relationRow R x ∧ 0 < μ s}
  have hrow_meas (x : X) : MeasurableSet (relationRow R x) := by
    exact hR.preimage (measurable_const.prodMk measurable_id)
  have hmeas (s : Set X) (hs : s ∈ C) : MeasurableSet s ∧ 0 < μ s := by
    obtain ⟨x, rfl, hp⟩ := hs
    exact ⟨hrow_meas x, hp⟩
  have hdisj (s : Set X) (hs : s ∈ C) (t : Set X) (ht : t ∈ C)
      (hne : s ≠ t) : Disjoint s t := by
    obtain ⟨x, rfl, _⟩ := hs
    obtain ⟨y, rfl, _⟩ := ht
    apply Set.disjoint_left.mpr
    intro z hxz hyz
    exact hne (relationRow_eq_of_inter_nonempty hsym htrans ⟨z, hxz, hyz⟩)
  have hcount : C.Countable := by
    let I := {s : Set X // s ∈ C}
    have hmI (i : I) : MeasurableSet i.val := (hmeas i.val i.property).1
    have hdI : Pairwise (fun i j : I => Disjoint i.val j.val) := by
      intro i j hij
      apply hdisj i.val i.property j.val j.property
      exact fun h => hij (Subtype.ext h)
    have hc := Measure.countable_meas_pos_of_disjoint_iUnion (μ := μ) hmI hdI
    have hU : {i : I | 0 < μ i.val} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (hmeas i.val i.property).2
    rw [hU] at hc
    let : Countable I := Set.countable_univ_iff.mp hc
    exact Set.countable_coe_iff.mp inferInstance
  have hback (x y : X) (h : ∃ s ∈ C, x ∈ s ∧ y ∈ s) : R x y := by
    obtain ⟨s, hs, hxs, hys⟩ := h
    obtain ⟨z, rfl, _⟩ := hs
    exact relationRow_square hsym htrans hxs hys
  refine ⟨C, hcount, hmeas, hdisj, ?_⟩
  apply Filter.Eventually.of_forall
  intro x
  by_cases hzero : μ (relationRow R x) = 0
  · have hno : ∀ᵐ y ∂μ, ¬ R x y := by
      simpa [ae_iff, relationRow] using hzero
    filter_upwards [hno] with y hy
    exact iff_of_false hy (fun h => hy (hback x y h))
  · apply Filter.Eventually.of_forall
    intro y
    constructor
    · intro hxy
      have hxx : R x x := htrans x y x hxy ((hsym x y).mp hxy)
      exact ⟨relationRow R x, ⟨x, rfl, bot_lt_iff_ne_bot.mpr hzero⟩, hxx, hxy⟩
    · exact hback x y

/-- An everywhere quasi-triangle kernel has the desired measurable zero classes. -/
theorem exists_countable_zero_classes_of_quasi_triangle [SFinite μ]
    (K : X → X → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ x y, 0 ≤ K x y)
    (htriangle : ∀ x y z, K x z ≤ 2 * K x y + 2 * K y z) :
    ∃ C : Set (Set X), C.Countable ∧
      (∀ s ∈ C, MeasurableSet s ∧ 0 < μ s) ∧
      (∀ s ∈ C, ∀ t ∈ C, s ≠ t → Disjoint s t) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 ↔ ∃ s ∈ C, x ∈ s ∧ y ∈ s) := by
  apply exists_countable_classes_of_transitive (fun x y => K x y = 0)
  · exact measurableSet_eq_fun hK measurable_const
  · intro x y
    rw [hsym x y]
  · intro x y z hxy hyz
    apply le_antisymm _ (hpos x z)
    simpa [hxy, hyz] using htriangle x y z

end SingletonTransfer.Structure.ZeroKernel
