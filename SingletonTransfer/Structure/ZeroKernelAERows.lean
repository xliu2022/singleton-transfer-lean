module

public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.Data.Quot

/-!
# Almost-everywhere row classes

The first steps in the measurable zero-class argument are formulated for a
relation: a.e. transitivity and symmetry give equal rows along almost every
edge. Any two such good rows are a.e. equal or a.e. disjoint.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Set Filter

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- The measurable row of a binary relation. -/
def rowSet (R : X → X → Prop) (x : X) : Set X := {y | R x y}

/-- A row is good when almost every adjacent point has the same row, modulo null sets. -/
def GoodRow (μ : Measure X) (R : X → X → Prop) (x : X) : Prop :=
  ∀ᵐ y ∂μ, R x y → rowSet R y =ᵐ[μ] rowSet R x

private theorem measurableSet_ae_section [SFinite μ]
    {P : X → X → X → Prop}
    (hP : MeasurableSet {p : (X × X) × X | P p.1.1 p.1.2 p.2}) :
    MeasurableSet {p : X × X | ∀ᵐ z ∂μ, P p.1 p.2 z} := by
  have hm : Measurable (fun p : X × X => μ {z | ¬ P p.1 p.2 z}) :=
    measurable_measure_prodMk_left hP.compl
  simpa only [ae_iff] using measurableSet_eq_fun hm measurable_const

/-- Swapping the first two variables of a measurable nested a.e. assertion. -/
theorem ae_ae_ae_swap_first [SFinite μ]
    {P : X → X → X → Prop}
    (hP : MeasurableSet {p : (X × X) × X | P p.1.1 p.1.2 p.2})
    (h : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, P x y z) :
    ∀ᵐ y ∂μ, ∀ᵐ x ∂μ, ∀ᵐ z ∂μ, P x y z :=
  (Measure.ae_ae_comm (measurableSet_ae_section hP)).mp h

/-- A.e. transitivity gives a.e. equality of rows along edges. -/
theorem ae_goodRow_of_ae_transitive [SFinite μ]
    (R : X → X → Prop)
    (hR : MeasurableSet {p : X × X | R p.1 p.2})
    (hsym : ∀ x y, R x y ↔ R y x)
    (htrans : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, R x y → R y z → R x z) :
    ∀ᵐ x ∂μ, GoodRow μ R x := by
  have hxy : MeasurableSet {p : (X × X) × X | R p.1.1 p.1.2} :=
    hR.preimage measurable_fst
  have hyz : MeasurableSet {p : (X × X) × X | R p.1.2 p.2} :=
    hR.preimage ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hxz : MeasurableSet {p : (X × X) × X | R p.1.1 p.2} :=
    hR.preimage ((measurable_fst.comp measurable_fst).prodMk measurable_snd)
  have hm : MeasurableSet {p : (X × X) × X |
      R p.1.1 p.1.2 → R p.1.2 p.2 → R p.1.1 p.2} := by
    convert hxy.compl.union (hyz.compl.union hxz) using 1
    ext p
    simp [imp_iff_not_or]
  have hswap := ae_ae_ae_swap_first hm htrans
  filter_upwards [htrans, hswap] with x hx hx'
  filter_upwards [hx, hx'] with y hxy' hyx'
  intro hr
  filter_upwards [hxy', hyx'] with z hxyz hyxz
  apply propext
  exact ⟨hxyz hr, hyxz ((hsym x y).mp hr)⟩

/-- Good rows can only coincide a.e. or be a.e. disjoint. -/
theorem goodRow_eq_or_aedisjoint {R : X → X → Prop} {x y : X}
    (hx : GoodRow μ R x) (hy : GoodRow μ R y) :
    rowSet R x =ᵐ[μ] rowSet R y ∨ AEDisjoint μ (rowSet R x) (rowSet R y) := by
  classical
  by_cases hzero : μ (rowSet R x ∩ rowSet R y) = 0
  · exact Or.inr hzero
  · left
    have hf : ∃ᵐ z ∂μ, z ∈ rowSet R x ∩ rowSet R y :=
      frequently_ae_mem_iff.mpr hzero
    obtain ⟨z, hz, hgood⟩ := (hf.and_eventually (hx.and hy)).exists
    exact (hgood.1 hz.1).symm.trans (hgood.2 hz.2)

/-- Positive good rows have only countably many distinct a.e. equivalence classes.
The representatives are measurable, positive, pairwise a.e. disjoint, and include
up to a.e. equality every positive good row. -/
theorem exists_countable_goodRow_representatives [SFinite μ]
    (R : X → X → Prop)
    (hR : MeasurableSet {p : X × X | R p.1 p.2}) :
    ∃ (I : Type u) (_ : Countable I) (A : I → Set X),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      (∀ i, ∃ x, GoodRow μ R x ∧ A i = rowSet R x) ∧
      Pairwise (fun i j => AEDisjoint μ (A i) (A j)) ∧
      (∀ x, GoodRow μ R x → 0 < μ (rowSet R x) →
        ∃ i, rowSet R x =ᵐ[μ] A i) := by
  classical
  let G := {x : X // GoodRow μ R x ∧ 0 < μ (rowSet R x)}
  let S : Setoid G :=
    { r := fun x y => rowSet R x.val =ᵐ[μ] rowSet R y.val
      iseqv := ⟨fun _ => Filter.EventuallyEq.rfl,
        fun h => h.symm, fun h₁ h₂ => h₁.trans h₂⟩ }
  let I := Quotient S
  let A : I → Set X := fun i => rowSet R i.out.val
  have hm (i : I) : MeasurableSet (A i) ∧ 0 < μ (A i) := by
    refine ⟨?_, i.out.property.2⟩
    exact hR.preimage (measurable_const.prodMk measurable_id)
  have hd : Pairwise (fun i j : I => AEDisjoint μ (A i) (A j)) := by
    intro i j hij
    rcases goodRow_eq_or_aedisjoint i.out.property.1 j.out.property.1 with he | he
    · exfalso
      apply hij
      have hh : (Quotient.mk S i.out : I) = Quotient.mk S j.out := Quotient.sound he
      simpa only [Quotient.out_eq] using hh
    · exact he
  have hcount : Countable I := by
    have hc := Measure.countable_meas_pos_of_disjoint_iUnion₀ (μ := μ)
      (fun i => (hm i).1.nullMeasurableSet) hd
    have hu : {i : I | 0 < μ (A i)} = Set.univ := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
      exact (hm i).2
    rw [hu] at hc
    exact Set.countable_univ_iff.mp hc
  refine ⟨I, hcount, A, hm, ?_, hd, ?_⟩
  · intro i
    exact ⟨i.out.val, i.out.property.1, rfl⟩
  · intro x hx hp
    let g : G := ⟨x, hx, hp⟩
    refine ⟨Quotient.mk S g, ?_⟩
    have he : rowSet R (Quotient.mk S g).out.val =ᵐ[μ] rowSet R x :=
      Quotient.mk_out (s := S) g
    exact he.symm

end SingletonTransfer.Structure.ZeroKernel
