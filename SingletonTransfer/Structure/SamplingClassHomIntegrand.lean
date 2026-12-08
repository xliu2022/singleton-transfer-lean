module

public import SingletonTransfer.Structure.SamplingClassification
public import SingletonTransfer.Structure.HypergraphonJoinHomFormula

/-! # Actual finite test integrands under the classified conditional cell laws -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Set Palette KGraph
open scoped BigOperators unitInterval

universe u v
variable {n q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]

attribute [local instance] Classical.propDecidable

omit [Fintype V] [DecidableEq V] [MeasurableSpace Ω] in
theorem hasZeroClass_iff_hasRoot_of_cells (A : Fin q → Set Ω)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (f : Fin (n+3) → JoinLabel q) (x : Fin (n+3) → Ω)
    (hx : ∀ a, x a ∈ zeroClassCell A (f a)) : HasZeroClass A x ↔ HasRoot f := by
  constructor
  · rintro ⟨a, i, hi⟩
    exact ⟨a, i, (mem_class_iff_cell_label A hdisj (f a) (x a) (hx a) i).mp hi⟩
  · rintro ⟨a, i, hi⟩
    exact ⟨a, i, (mem_class_iff_cell_label A hdisj (f a) (x a) (hx a) i).mpr hi⟩

omit [Fintype V] [DecidableEq V] [MeasurableSpace Ω] in
theorem distinctZeroClasses_iff_distinctRoots_of_cells (A : Fin q → Set Ω)
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (f : Fin (n+3) → JoinLabel q) (x : Fin (n+3) → Ω)
    (hx : ∀ a, x a ∈ zeroClassCell A (f a)) : DistinctZeroClasses A x ↔ DistinctRoots f := by
  constructor
  · intro h a b i ha hb
    exact h a b i ((mem_class_iff_cell_label A hdisj (f a) (x a) (hx a) i).mpr ha)
      ((mem_class_iff_cell_label A hdisj (f b) (x b) (hx b) i).mpr hb)
  · intro h a b i ha hb
    exact h a b i ((mem_class_iff_cell_label A hdisj (f a) (x a) (hx a) i).mp ha)
      ((mem_class_iff_cell_label A hdisj (f b) (x b) (hx b) i).mp hb)

theorem ae_testCoordinate_mem_zeroClassCells (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A : Fin q → Set Ω) (hA : ∀ i, MeasurableSet (A i))
    [∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l)]
    (f : V → JoinLabel q) :
    ∀ᵐ x : Coordinates (n+3) V Ω ∂coordinateMeasureWith
      (fun a => zeroClassConditionalLaw μ A (f a)),
      ∀ a, x.1 a ∈ zeroClassCell A (f a) := by
  apply ae_all_iff.mpr
  intro a
  exact (Measure.quasiMeasurePreserving_fst
    (μ := Measure.pi (fun a => zeroClassConditionalLaw μ A (f a)))
    (ν := Measure.pi (fun _ : AuxFace (n+3) V => (volume : Measure I)))).ae
    ((measurePreserving_eval (fun a => zeroClassConditionalLaw μ A (f a)) a).quasiMeasurePreserving.ae
      (ae_cond_mem (μ := μ) (measurableSet_zeroClassCell A hA (f a))))

/-- The original kernel's actual finite test integrand equals the actual
join integrand under every conditional cell pattern, with all shared proper
faces preserved. -/
theorem ae_homIntegrand_eq_kernelJoin_of_cell_rule
    (W : Hypergraphon (n+3) Ω) (G : KGraph (n+3) V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin q → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    [∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l)]
    (hrule : ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      W.value x = if HasZeroClass A x.1 then
        (if DistinctZeroClasses A x.1 then 1 else 0) else W.value x)
    (f : V → JoinLabel q) :
    ∀ᵐ x ∂coordinateMeasureWith (fun a => zeroClassConditionalLaw μ A (f a)),
      W.homIntegrand G x = (W.kernelJoin q).homIntegrand G (kernelJoinGlue f x) := by
  let ν := fun a => zeroClassConditionalLaw μ A (f a)
  have hcells := ae_testCoordinate_mem_zeroClassCells (n := n) μ A hA f
  have hedge (e : G.edges) : ∀ᵐ x ∂coordinateMeasureWith ν,
      W.edgeValue ⟨e.val, G.uniform _ e.property⟩ x =
        (W.kernelJoin q).edgeValue ⟨e.val, G.uniform _ e.property⟩ (kernelJoinGlue f x) := by
    let emb := edgeEmbedding (⟨e.val, G.uniform _ e.property⟩ : EdgeSet (n+3) V)
    have hac := coordinateMeasureWith_absolutelyContinuous (k := n+3) μ (fun a => ν (emb a))
      (fun a => zeroClassConditionalLaw_absolutelyContinuous μ A (f (emb a)))
    have hrestricted := (measurePreserving_restrict_with (k := n+3) ν emb).quasiMeasurePreserving.ae
      (hrule.filter_mono hac.ae_le)
    filter_upwards [hrestricted, hcells] with x hx hc
    have hm (a : Fin (n+3)) : (restrict emb x).1 a ∈ zeroClassCell A (f (emb a)) := hc (emb a)
    rw [hasZeroClass_iff_hasRoot_of_cells A hdisj (fun a => f (emb a)) (restrict emb x).1 hm,
      distinctZeroClasses_iff_distinctRoots_of_cells A hdisj (fun a => f (emb a))
        (restrict emb x).1 hm] at hx
    exact hx
  filter_upwards [ae_all_iff.mpr hedge] with x hx
  exact Finset.prod_congr rfl (fun e _ => hx e)

/-- Integration of a classified finite test leaves exactly its induced
data graph with the genuine normalized residual measure. -/
theorem integral_homIntegrand_conditional_cells
    (W : Hypergraphon (n+3) Ω) (G : KGraph (n+3) V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Fin q → Set Ω)
    (hA : ∀ i, MeasurableSet (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    [∀ l, IsProbabilityMeasure (zeroClassConditionalLaw μ A l)]
    (hrule : ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      W.value x = if HasZeroClass A x.1 then
        (if DistinctZeroClasses A x.1 then 1 else 0) else W.value x)
    (l : V → Option (Fin q)) :
    (∫ x, W.homIntegrand G x ∂coordinateMeasureWith
      (fun a => zeroClassConditionalLaw μ A ((kernelJoinOptionEquiv q).symm (l a)))) =
      if NoRepeatedRootLabels G.toPalette l then
        W.homDensity μ[|zeroClassResidual A] (G.induce (rootDataColors l)) else 0 := by
  have he := integral_congr_ae (W.ae_homIntegrand_eq_kernelJoin_of_cell_rule G μ A hA hdisj hrule
    ((kernelJoinOptionEquiv q).symm ∘ l))
  simp only [Function.comp_apply] at he
  rw [he]
  by_cases hl : NoRepeatedRootLabels G.toPalette l
  · simp_rw [W.kernelJoin_homIntegrand_of_admissible G l hl]
    rw [ite_eq_left hl, integral_restrict_with _ _ (W.measurable_homIntegrand _)]
    have he : (fun v : rootDataColors l =>
        zeroClassConditionalLaw μ A ((kernelJoinOptionEquiv q).symm (l v.val))) =
          fun _ : rootDataColors l => μ[|zeroClassResidual A] := by
      funext v
      rw [(mem_rootDataColors l v.val).mp v.property]
      rfl
    change (∫ x, W.homIntegrand (G.induce (rootDataColors l)) x ∂coordinateMeasureWith
      (fun v : rootDataColors l => zeroClassConditionalLaw μ A ((kernelJoinOptionEquiv q).symm (l v.val)))) = _
    rw [he, coordinateMeasureWith_const]
    rfl
  · simp_rw [W.kernelJoin_homIntegrand_of_not_admissible G l hl]
    simp only [integral_zero, ite_eq_right hl]

end SingletonTransfer.Structure.Hypergraphon
