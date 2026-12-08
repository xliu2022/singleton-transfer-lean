module

public import SingletonTransfer.Structure.SamplingAttachedGraph
public import SingletonTransfer.Structure.SamplingExtensions
public import SingletonTransfer.Structure.SamplingKernelRelabel

/-!
# Positivity of the actual simultaneous pair extension

The conditional completion integrals factor over genuinely disjoint fresh
blocks. The gluing map has the full product law, and absolute continuity of
the changed vertex laws transfers the resulting positive density to ordinary
sampling. This is the analytic extension step in Lemma 3.4.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon.PairAttachment

open MeasureTheory Sampling Function Filter
open scoped BigOperators unitInterval

universe u v
variable {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {Ω : Type v} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

def completionIntegrand (W : Hypergraphon (n+3) Ω) (p : Pair V)
    (x : Coordinates (n+3) V Ω × PairCompletion (n+1) Ω) : ℝ :=
  W.value (pairCoordinates (x.1.1 p.val.1) (x.1.1 p.val.2)
    (overwritePairCoordinate (x.1.2 (pairFace p)) x.2))

omit [Fintype V] in
theorem measurable_completionIntegrand (W : Hypergraphon (n+3) Ω) (p : Pair V) :
    Measurable (completionIntegrand W p) := by
  unfold completionIntegrand
  apply W.measurable_value.comp
  unfold pairCoordinates overwritePairCoordinate
  fun_prop

def extensionProduct (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V) : CoreSpace n V Ω → ℝ :=
  extensionIntegrand (W.homIntegrand Q) (completionIntegrand W)

theorem measurable_extensionProduct (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V) :
    Measurable (extensionProduct W Q) := by
  apply (W.measurable_homIntegrand Q).comp measurable_fst |>.mul
  exact Finset.measurable_prod _ (fun p _ => (measurable_completionIntegrand W p).comp
    (measurable_fst.prodMk ((measurable_pi_apply p).comp measurable_snd)))

theorem extensionProduct_range (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V)
    (x : CoreSpace n V Ω) : 0 ≤ extensionProduct W Q x ∧ extensionProduct W Q x ≤ 1 := by
  have hprod0 : 0 ≤ ∏ p : Pair V, completionIntegrand W p (x.1, x.2 p) :=
    Finset.prod_nonneg (fun _ _ => W.nonneg _)
  have hprod1 : (∏ p : Pair V, completionIntegrand W p (x.1, x.2 p)) ≤ 1 :=
    Finset.prod_le_one₀ (fun _ _ => W.nonneg _) (fun _ _ => W.le_one _)
  exact ⟨mul_nonneg (W.homIntegrand_nonneg Q _) hprod0,
    (mul_le_of_le_one_left hprod0 (W.homIntegrand_le_one Q _)).trans hprod1⟩

theorem extensionProduct_ne_zero_implies_graph (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V)
    (x : GlueSpace n V Ω) (hx : extensionProduct W Q x.1 ≠ 0) :
    W.homIntegrand (graph Q) (glue x) ≠ 0 := by
  have hh := mul_ne_zero_iff.mp hx
  apply ne_of_gt
  apply homIntegrand_glue_pos W Q x
  · exact lt_of_le_of_ne (W.homIntegrand_nonneg Q _) (Ne.symm hh.1)
  · intro p
    have hp := Finset.prod_ne_zero_iff.mp hh.2 p (Finset.mem_univ _)
    exact lt_of_le_of_ne (W.nonneg _) (Ne.symm hp)

/-- Actual positive conditional pair probabilities extend a positive base
homomorphism event to a positive ordinary density of the concrete attachment. -/
theorem homDensity_graph_pos (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hbase : 0 < ∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν)
    (hpairs : ∀ᵐ (x : Coordinates (n+3) V Ω) ∂coordinateMeasureWith ν, ∀ p : Pair V,
      0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2) (x.2 (pairFace p))) :
    0 < W.homDensity μ (graph Q) := by
  have hext : 0 < ∫ x, extensionProduct W Q x ∂coreMeasure μ ν := by
    apply integral_extensionIntegrand_pos (W.measurable_homIntegrand Q)
      (measurable_completionIntegrand W)
      (fun x => ⟨W.homIntegrand_nonneg Q x, W.homIntegrand_le_one Q x⟩)
      (fun _ _ => ⟨W.nonneg _, W.le_one _⟩) hbase
    exact hpairs.mono (fun _ h _ => h)
  have hfull : 0 < ∫ x : GlueSpace n V Ω, extensionProduct W Q x.1 ∂glueMeasure μ ν := by
    simpa only [glueMeasure, integral_fun_fst, probReal_univ, one_smul] using hext
  have hiE : Integrable (fun x : GlueSpace n V Ω => extensionProduct W Q x.1) (glueMeasure μ ν) :=
    integrable_of_range_unit ((measurable_extensionProduct W Q).comp measurable_fst)
      (fun x => extensionProduct_range W Q x.1)
  have hm := measurePreserving_glue (n := n) μ ν
  have hiG : Integrable (fun x : GlueSpace n V Ω => W.homIntegrand (graph Q) (glue x))
      (glueMeasure μ ν) := integrable_of_range_unit
    ((W.measurable_homIntegrand (graph Q)).comp hm.measurable)
    (fun x => ⟨W.homIntegrand_nonneg (graph Q) _, W.homIntegrand_le_one (graph Q) _⟩)
  have hsupport := (integral_pos_iff_support_of_nonneg
    (fun x : GlueSpace n V Ω => (extensionProduct_range W Q x.1).1) hiE).mp hfull
  have hfullG : 0 < ∫ x : GlueSpace n V Ω, W.homIntegrand (graph Q) (glue x) ∂glueMeasure μ ν := by
    apply (integral_pos_iff_support_of_nonneg (fun x => W.homIntegrand_nonneg (graph Q) _) hiG).mpr
    exact hsupport.trans_le (measure_mono (extensionProduct_ne_zero_implies_graph W Q))
  have heq : (∫ x, W.homIntegrand (graph Q) (glue x) ∂glueMeasure μ ν) =
      ∫ x, W.homIntegrand (graph Q) x ∂coordinateMeasureWith (vertexLaw μ ν) := by
    rw [← hm.map_eq]
    exact (integral_map_of_stronglyMeasurable hm.measurable
      (W.measurable_homIntegrand (graph Q)).stronglyMeasurable).symm
  rw [heq] at hfullG
  by_contra h
  have hz : W.homDensity μ (graph Q) = 0 :=
    le_antisymm (le_of_not_gt h) (W.homDensity_nonneg μ (graph Q))
  have hzero := (integral_eq_zero_iff_of_nonneg (W.homIntegrand_nonneg (graph Q))
    (W.integrable_homIntegrand (graph Q) μ)).mp hz
  have hac : ∀ j, vertexLaw (n := n) μ ν j ≪ μ := by
    intro j
    cases j with
    | inl j => exact hν j
    | inr _ => exact Measure.AbsolutelyContinuous.rfl
  have hzero' := hzero.filter_mono
    (coordinateMeasureWith_absolutelyContinuous μ (vertexLaw μ ν) hac).ae_le
  have hbad := integral_eq_zero_of_ae hzero'
  exact (ne_of_gt hfullG) hbad

end SingletonTransfer.Structure.Hypergraphon.PairAttachment
