module

public import SingletonTransfer.Structure.ZeroKernelAERows
public import SingletonTransfer.Structure.ZeroKernelMeasure

/-!
# Countable zero classes under almost-everywhere transitivity

This file proves the measure-theoretic block decomposition needed after the
finite-partition CNSD argument. It accepts a.e. transitivity rather than silently
replacing it by an everywhere equivalence relation.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory Set Filter

universe u
variable {X : Type u} [MeasurableSpace X] {μ : Measure X}

/-- For a positive good row, a.e. equality to that row forces membership in it,
for almost every candidate vertex. The converse is the good-row property. -/
theorem ae_mem_of_row_eq [SFinite μ]
    (R : X → X → Prop)
    (hR : MeasurableSet {p : X × X | R p.1 p.2})
    (hsym : ∀ x y, R x y ↔ R y x)
    {a : X} (ha : GoodRow μ R a) (hpos : 0 < μ (rowSet R a)) :
    ∀ᵐ x ∂μ, rowSet R x =ᵐ[μ] rowSet R a → x ∈ rowSet R a := by
  classical
  have hm : MeasurableSet (rowSet R a) :=
    hR.preimage (measurable_const.prodMk measurable_id)
  have hb : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      x ∈ rowSet R a → (R x y ↔ y ∈ rowSet R a) := by
    filter_upwards [ha] with x hx
    by_cases hax : R a x
    · filter_upwards [hx hax] with y hy
      intro _
      exact Iff.of_eq hy
    · exact Filter.Eventually.of_forall (fun _ h => (hax h).elim)
  have hmb : MeasurableSet {p : X × X |
      p.1 ∈ rowSet R a → (R p.1 p.2 ↔ p.2 ∈ rowSet R a)} :=
    (hm.preimage measurable_fst).imp (hR.iff (hm.preimage measurable_snd))
  have hb' := (Measure.ae_ae_comm hmb).mp hb
  filter_upwards [hb'] with x hx
  intro heq
  have hf : ∃ᵐ y ∂μ, y ∈ rowSet R a := frequently_ae_mem_iff.mpr (ne_of_gt hpos)
  obtain ⟨y, hy, hg⟩ := (hf.and_eventually (heq.and hx)).exists
  have hxy : R x y := (Iff.of_eq hg.1).mpr hy
  exact (hg.2 hy).mp ((hsym x y).mp hxy)

/-- A symmetric measurable relation whose rows agree along a.e. edge admits a
countable measurable positive-block decomposition with pairwise a.e. disjoint blocks. -/
theorem exists_ae_disjoint_classes_of_ae_goodRow [SFinite μ]
    (R : X → X → Prop)
    (hR : MeasurableSet {p : X × X | R p.1 p.2})
    (hsym : ∀ x y, R x y ↔ R y x)
    (hgood : ∀ᵐ x ∂μ, GoodRow μ R x) :
    ∃ (I : Type u) (_ : Countable I) (A : I → Set X),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => AEDisjoint μ (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, R x y ↔ ∃ i, x ∈ A i ∧ y ∈ A i) := by
  classical
  obtain ⟨I, hI, A, hm, hrep, hd, hcover⟩ :=
    exists_countable_goodRow_representatives (μ := μ) R hR
  let _ : Countable I := hI
  have hb (i : I) : ∀ᵐ x ∂μ, x ∈ A i → rowSet R x =ᵐ[μ] A i := by
    obtain ⟨a, ha, heq⟩ := hrep i
    rw [heq]
    exact ha
  have hr (i : I) : ∀ᵐ x ∂μ, rowSet R x =ᵐ[μ] A i → x ∈ A i := by
    obtain ⟨a, ha, heq⟩ := hrep i
    rw [heq]
    apply ae_mem_of_row_eq R hR hsym ha
    simpa [heq] using (hm i).2
  have hb_all : ∀ᵐ x ∂μ, ∀ i, x ∈ A i → rowSet R x =ᵐ[μ] A i :=
    ae_all_iff.mpr hb
  have hr_all : ∀ᵐ x ∂μ, ∀ i, rowSet R x =ᵐ[μ] A i → x ∈ A i :=
    ae_all_iff.mpr hr
  refine ⟨I, hI, A, hm, hd, ?_⟩
  filter_upwards [hgood, hb_all, hr_all] with x hx hbx hrx
  have hbxy : ∀ᵐ y ∂μ, ∀ i, x ∈ A i → (R x y ↔ y ∈ A i) := by
    apply ae_all_iff.mpr
    intro i
    by_cases hxi : x ∈ A i
    · filter_upwards [hbx i hxi] with y hy
      intro _
      exact Iff.of_eq hy
    · exact Filter.Eventually.of_forall (fun _ hi => (hxi hi).elim)
  by_cases hzero : μ (rowSet R x) = 0
  · have hno : ∀ᵐ y ∂μ, ¬ R x y := by
      simpa [ae_iff, rowSet] using hzero
    filter_upwards [hno, hbxy] with y hy hby
    refine iff_of_false hy ?_
    rintro ⟨i, hxi, hyi⟩
    exact hy ((hby i hxi).mpr hyi)
  · obtain ⟨i, hi⟩ := hcover x hx (bot_lt_iff_ne_bot.mpr hzero)
    have hxi := hrx i hi
    filter_upwards [hbxy] with y hby
    constructor
    · intro hxy
      exact ⟨i, hxi, (hby i hxi).mp hxy⟩
    · rintro ⟨j, hxj, hyj⟩
      exact (hby j hxj).mpr hyj

/-- The full measurable block decomposition from a.e. transitivity.
The classes are literally disjoint measurable sets of positive measure. -/
theorem exists_disjoint_classes_of_ae_transitive [SFinite μ]
    (R : X → X → Prop)
    (hR : MeasurableSet {p : X × X | R p.1 p.2})
    (hsym : ∀ x y, R x y ↔ R y x)
    (htrans : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ, R x y → R y z → R x z) :
    ∃ (I : Type u) (_ : Countable I) (A : I → Set X),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, R x y ↔ ∃ i, x ∈ A i ∧ y ∈ A i) := by
  classical
  obtain ⟨I, hI, A, hm, hd, hrel⟩ :=
    exists_ae_disjoint_classes_of_ae_goodRow R hR hsym
      (ae_goodRow_of_ae_transitive R hR hsym htrans)
  let _ : Countable I := hI
  obtain ⟨B, _, hAB, hBmeas, hBdisj⟩ :=
    exists_subordinate_pairwise_disjoint (fun i => (hm i).1.nullMeasurableSet) hd
  refine ⟨I, hI, B, ?_, hBdisj, ?_⟩
  · intro i
    exact ⟨hBmeas i, (measure_congr (hAB i)) ▸ (hm i).2⟩
  · have hAB_all : ∀ᵐ x ∂μ, ∀ i, (x ∈ A i ↔ x ∈ B i) := by
      apply ae_all_iff.mpr
      intro i
      exact (hAB i).mono (fun _ h => Iff.of_eq h)
    filter_upwards [hrel, hAB_all] with x hx hABx
    filter_upwards [hx, hAB_all] with y hxy hABy
    rw [hxy]
    exact exists_congr (fun i => and_congr (hABx i) (hABy i))

/-- The zero-class decomposition for a measurable nonnegative kernel with an a.e.
quasi-triangle bound. Symmetry is stated pointwise; no diagonal condition is used. -/
theorem exists_zero_classes_of_ae_quasi_triangle [SFinite μ]
    (K : X → X → ℝ)
    (hK : Measurable (fun p : X × X => K p.1 p.2))
    (hsym : ∀ x y, K x y = K y x)
    (hpos : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, 0 ≤ K x y)
    (htriangle : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂μ,
      K x z ≤ 2 * K x y + 2 * K y z) :
    ∃ (I : Type u) (_ : Countable I) (A : I → Set X),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, K x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) := by
  apply exists_disjoint_classes_of_ae_transitive (fun x y => K x y = 0)
  · exact measurableSet_eq_fun hK measurable_const
  · intro x y
    rw [hsym x y]
  · exact ae_zero_trans_of_ae_quasi_triangle hpos htriangle

end SingletonTransfer.Structure.ZeroKernel
