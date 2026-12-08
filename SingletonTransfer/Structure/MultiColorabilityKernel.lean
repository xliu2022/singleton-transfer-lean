module

public import SingletonTransfer.Structure.MultiColorabilityAnchor
public import SingletonTransfer.Structure.FiniteTemplateSaturation
public import SingletonTransfer.Structure.SamplingSelectedColorability
public import SingletonTransfer.Structure.SamplingSelectedClassPairs
public import SingletonTransfer.Structure.FiniteGraphKernel

/-!
# All actual extremal kernels for the finite list of templates

The genuine finite zero-class partition and a positive extremal template
anchor are obtained from extremality.  Selected pair attachments force every
missing anchor triple to have zero conditional edge density.  Equality in
the actual edge bound then saturates all other cells and determines every
finite homomorphism density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory ProbabilityTheory Sampling Palette KGraph Set WeightedKernel
open scoped unitInterval

attribute [local instance] Classical.propDecidable

universe u v
variable {ι : Type u} {m : ℕ} {Ω : Type v} [MeasurableSpace Ω]

theorem averagedEdgeValue_zero_of_template_anchor
    (T : ι → KGraph 3 (Fin m)) (hm : 2 ≤ m) (i : ι)
    (hpair : PairCoveredOn (T i).toPalette Finset.univ)
    (hcount : ∀ j, (T i).edges.card = (T j).edges.card)
    (W : Hypergraphon 3 Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ j, W.homDensity μ (MultiColorability.family T j) = 0)
    (A : Fin m → Set Ω) (hA : ∀ j, MeasurableSet (A j)) (hpos : ∀ j, 0 < μ (A j))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ j, x ∈ A j ∧ y ∈ A j)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    (hanchor : 0 < ∫ x, W.homIntegrand (T i) x
      ∂coordinateMeasureWith (fun j => μ[|A j]))
    (f : Fin 3 → Fin m) (hf : tupleEdge f ∉ (T i).edges) :
    W.averagedEdgeValue (fun j => μ[|A j]) f = 0 := by
  let ν : Fin m → Measure Ω := fun j => μ[|A j]
  let : ∀ j, IsProbabilityMeasure (ν j) :=
    fun j => cond_isProbabilityMeasure (ne_of_gt (hpos j))
  apply le_antisymm _ (W.averagedEdgeValue_range ν f).1
  by_contra hn
  have hpositive : 0 < W.averagedEdgeValue ν f := lt_of_not_ge hn
  let E := (T i).disjointSum (edgeGraph 3)
  let labels : Fin m ⊕ Fin 3 → Fin m := Sum.elim id f
  let ξ : Fin m ⊕ Fin 3 → Measure Ω := Sum.elim ν (fun a => ν (f a))
  let : ∀ v, IsProbabilityMeasure (ξ v) := fun v => by
    cases v with
    | inl j => exact inferInstanceAs (IsProbabilityMeasure (ν j))
    | inr a => exact inferInstanceAs (IsProbabilityMeasure (ν (f a)))
  have hξ : ξ = fun v => μ[|A (labels v)] := by
    funext v
    cases v <;> rfl
  have hbase : 0 < ∫ x, W.homIntegrand E x ∂coordinateMeasureWith ξ := by
    change 0 < ∫ x, W.homIntegrand ((T i).disjointSum (edgeGraph 3)) x
      ∂coordinateMeasureWith (Sum.elim ν (fun a => ν (f a)))
    rw [W.integral_homIntegrand_disjointSum_with (by decide)]
    have he : (∫ x, W.homIntegrand (edgeGraph 3) x
        ∂coordinateMeasureWith (fun a => ν (f a))) = W.averagedEdgeValue ν f := by
      simp_rw [W.homIntegrand_edgeGraph]
      rfl
    rw [he]
    exact mul_pos hanchor hpositive
  have hpairs := W.ae_conditionalClass_selected_pair_positive μ A hA hpos hdisj hzero
    hstation labels
  rw [← hξ] at hpairs
  have hsmall := PairAttachment.card_vertex_le_bound_of_card_le E hm
    (by simp only [Fintype.card_sum, Fintype.card_fin, le_refl])
  obtain ⟨j, ⟨g⟩⟩ := W.exists_template_hom_graphOn_of_pos T μ hF E
    (PairAttachment.differentLabelPairs labels) hsmall ξ
    (fun v => by rw [hξ]; exact cond_absolutelyContinuous) hbase hpairs
  exact hf (PairAttachment.tupleEdge_mem_of_disjoint_edge_attachment_hom
    (T i) (T j) hpair rfl (hcount j) f g)

/-- A genuine extremal kernel must have the profile of one actual uniform
template.  No partition, representation, or stability premise is supplied. -/
theorem homProfile_eq_template_of_multiColorability [Nonempty ι]
    (T : ι → KGraph 3 (Fin m)) (hm : 3 ≤ m) (α : ℝ)
    (hT : ∀ i, lagrangian (T i).toPalette = α)
    (hTu : ∀ i, (T i).uniformValue = α)
    (hunique : ∀ i (x : Fin m → ℝ), IsProbabilityWeight x →
      weightedValue (T i).toPalette x = lagrangian (T i).toPalette →
        x = fun _ => 1 / (m : ℝ))
    (hpair : ∀ i, PairCoveredOn (T i).toPalette Finset.univ)
    (hcount : ∀ i j, (T i).edges.card = (T j).edges.card)
    (W : Hypergraphon 3 Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (MultiColorability.family T)) :
    ∃ i, W.homProfile μ = (finiteGraphTemplate (T i) (by omega)).profile := by
  obtain ⟨i, A, hA, hdisj, hzero, hR, hstation, hanchor⟩ :=
    W.exists_uniform_template_anchor T hm α hT hunique μ hF hext
  let ν : Fin m → Measure Ω := fun j => μ[|A j]
  let : ∀ j, IsProbabilityMeasure (ν j) :=
    fun j => cond_isProbabilityMeasure (ne_of_gt (hA j).2.1)
  let L := finiteGraphTemplate (T i) (by omega : 0 < m)
  let : ∀ j : Fin L.classCount, IsProbabilityMeasure (ν j) :=
    fun j => cond_isProbabilityMeasure (ne_of_gt (hA j).2.1)
  have hw : L.weight = fun j => μ.real (A j) := by
    funext j
    exact (hA j).2.2.symm
  have hmix : mixtureMeasure L.weight ν = μ := by
    rw [hw]
    exact mixtureMeasure_finite_zeroClasses μ A (fun j => (hA j).1) hdisj hR
  have hmissing (f : Fin 3 → Fin m) (hf : f ∉ L.palette.tuples) :
      W.averagedEdgeValue ν f = 0 := by
    apply W.averagedEdgeValue_zero_of_template_anchor T (by omega) i (hpair i) (hcount i)
      μ hF A (fun j => (hA j).1) (fun j => (hA j).2.1) hdisj hzero hstation hanchor f
    exact fun he => hf (mem_toPalette.mpr he)
  have hedensity : W.edgeDensity μ = weightedValue L.palette L.weight := by
    have he := hext.trans (MultiColorability.density_family T (by omega) α hT)
    have hval : weightedValue L.palette L.weight = α := by
      change weightedValue (T i).toPalette (fun _ => 1 / (m : ℝ)) = α
      simpa only [uniformValue, Fintype.card_fin] using hTu i
    exact he.trans hval.symm
  exact ⟨i, W.homProfile_eq_template_of_zero_missing_cells L ν μ hmix hmissing hedensity⟩

end SingletonTransfer.Structure.Hypergraphon
