module

public import SingletonTransfer.Structure.HypergraphonJoin
public import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
# Splitting an actual join sample into labels and data coordinates

The splitting is a measure-preserving equivalence. Consequently every integrable
observable of the joined kernel is a finite weighted sum of actual data-coordinate
integrals, with every proper-face coordinate retained and shared.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory
open scoped unitInterval BigOperators ENNReal

universe u v
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

def kernelJoinGlue (l : V → JoinLabel q) (x : Coordinates k V Ω) :
    Coordinates k V (KernelJoinVertex q Ω) := (fun v => (x.1 v, l v), x.2)

omit [Fintype V] [DecidableEq V] in
@[fun_prop] theorem measurable_kernelJoinGlue (l : V → JoinLabel q) :
    Measurable (kernelJoinGlue (k := k) (Ω := Ω) l) := by
  unfold kernelJoinGlue
  fun_prop

def kernelJoinSplitEquiv : Coordinates k V (KernelJoinVertex q Ω) ≃ᵐ
    (V → JoinLabel q) × Coordinates k V Ω :=
  (((MeasurableEquiv.arrowProdEquivProdArrow Ω (JoinLabel q) V).trans
    MeasurableEquiv.prodComm).prodCongr
      (MeasurableEquiv.refl (AuxFace k V → I))).trans MeasurableEquiv.prodAssoc

omit [Fintype V] [DecidableEq V] in
theorem kernelJoinSplitEquiv_symm_apply (l : V → JoinLabel q) (x : Coordinates k V Ω) :
    kernelJoinSplitEquiv.symm (l, x) = kernelJoinGlue l x := rfl

theorem measurePreserving_kernelJoinSplitEquiv (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) :
    MeasurePreserving (kernelJoinSplitEquiv (k := k) (V := V) (q := q) (Ω := Ω))
      (coordinateMeasure (kernelJoinMeasure μ q b w))
      ((Measure.pi (fun _ : V => kernelJoinLabelMeasure q b w)).prod
        (coordinateMeasure μ)) := by
  exact (measurePreserving_prodAssoc
    (Measure.pi (fun _ : V => kernelJoinLabelMeasure q b w))
    (Measure.pi (fun _ : V => μ))
    (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))).comp
      ((Measure.measurePreserving_swap.comp
        (measurePreserving_arrowProdEquivProdArrow Ω (JoinLabel q) V
          (fun _ => μ) (fun _ => kernelJoinLabelMeasure q b w))).prod
        (MeasurePreserving.id _))

omit [DecidableEq V] in
theorem kernelJoinLabelTuple_mass (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (l : V → JoinLabel q) :
    (Measure.pi (fun _ : V => kernelJoinLabelMeasure q b w)).real {l} =
      ∏ v, kernelJoinLabelWeight q b w (l v) := by
  rw [measureReal_def, Measure.pi_singleton, ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro v _
  rw [kernelJoinLabelMeasure_singleton, ENNReal.toReal_ofReal]
  cases l v <;> assumption

/-- Exact integration over the genuine joined vertex law, split by all finite labels. -/
theorem integral_kernelJoin_split (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (f : Coordinates k V (KernelJoinVertex q Ω) → ℝ)
    (hf : Integrable f (coordinateMeasure (kernelJoinMeasure μ q b w))) :
    (∫ x, f x ∂coordinateMeasure (kernelJoinMeasure μ q b w)) =
      ∑ l : V → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) *
        ∫ x, f (kernelJoinGlue l x) ∂coordinateMeasure μ := by
  have hm := measurePreserving_kernelJoinSplitEquiv (k := k) (V := V) (q := q) μ b w
  have hi : Integrable (fun p => f (kernelJoinSplitEquiv.symm p))
      ((Measure.pi (fun _ : V => kernelJoinLabelMeasure q b w)).prod
        (coordinateMeasure μ)) :=
    hm.symm.integrable_comp_emb kernelJoinSplitEquiv.symm.measurableEmbedding |>.mpr hf
  have he := hm.symm.integral_comp' f
  rw [integral_prod _ hi, integral_fintype hi.integral_prod_left] at he
  simpa only [kernelJoinSplitEquiv_symm_apply, kernelJoinLabelTuple_mass b w hb hw,
    smul_eq_mul] using he.symm

/-- A prescribed finite label pattern contributes exactly its product label mass. -/
theorem integral_kernelJoin_label_fiber (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (l : V → JoinLabel q)
    (f : Coordinates k V (KernelJoinVertex q Ω) → ℝ)
    (hf : Integrable f (coordinateMeasure (kernelJoinMeasure μ q b w))) :
    (∫ x, if (fun v => (x.1 v).2) = l then f x else 0
      ∂coordinateMeasure (kernelJoinMeasure μ q b w)) =
      (∏ v, kernelJoinLabelWeight q b w (l v)) *
        ∫ x, f (kernelJoinGlue l x) ∂coordinateMeasure μ := by
  classical
  have hs : MeasurableSet {x : Coordinates k V (KernelJoinVertex q Ω) |
      (fun v => (x.1 v).2) = l} := measurableSet_eq_fun (by fun_prop) measurable_const
  have hi : Integrable (fun x => if (fun v => (x.1 v).2) = l then f x else 0)
      (coordinateMeasure (kernelJoinMeasure μ q b w)) := by
    apply (hf.indicator hs).congr
    filter_upwards [] with x
    by_cases hx : (fun v => (x.1 v).2) = l
    · rw [Set.indicator_of_mem (f := f) (s := {x | (fun v => (x.1 v).2) = l}) hx,
        ite_eq_left hx]
    · rw [Set.indicator_of_notMem (f := f) (s := {x | (fun v => (x.1 v).2) = l}) hx,
        ite_eq_right hx]
  rw [integral_kernelJoin_split μ b w hb hw _ hi]
  have hinner (l' : V → JoinLabel q) :
      (∫ x, if (fun v => ((kernelJoinGlue l' x).1 v).2) = l
          then f (kernelJoinGlue l' x) else 0 ∂coordinateMeasure μ) =
        if l' = l then ∫ x, f (kernelJoinGlue l' x) ∂coordinateMeasure μ else 0 := by
    change (∫ x, if l' = l then f (kernelJoinGlue l' x) else 0 ∂coordinateMeasure μ) = _
    by_cases h : l' = l <;> simp [h]
  simp_rw [hinner, mul_ite, mul_zero]
  simp

end SingletonTransfer.Structure.Hypergraphon
