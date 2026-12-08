module

public import SingletonTransfer.Structure.SamplingAttachmentPositivity

/-!
# Attaching fresh edges only at selected pairs

The enlarged vertex space and its actual independent gluing law are the same
as for the full pair attachment.  Only the requested pairs contribute edges;
the unused fresh vertices remain isolated.  A completion factor at an
unselected pair is exactly one, so the existing finite product integration
theorem proves positivity without imposing any condition at that pair.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon.PairAttachment

open KGraph Function MeasureTheory Sampling Filter
open scoped BigOperators unitInterval

universe u v
variable {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {Ω : Type v} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

/-- The actual extension with an edge attached only at each selected pair. -/
def graphOn (Q : KGraph (n+3) V) (R : Finset (Pair V)) :
    KGraph (n+3) (Vertex n V) where
  edges := Q.edges.image (fun e => e.image (oldEmbedding : V ↪ Vertex n V)) ∪
    R.image (fun p => tupleEdge (edgeEmbedding (n := n) p))
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with he | he
    · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
      rw [Finset.card_image_of_injective _ oldEmbedding.injective]
      exact Q.uniform d hd
    · obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp he
      exact tupleEdge_card _ (edgeEmbedding p).injective

def inclusionOn (Q : KGraph (n+3) V) (R : Finset (Pair V)) :
    KGraph.Embedding Q (graphOn Q R) where
  toFun := oldEmbedding
  injective := oldEmbedding.injective
  map_edge e he := Finset.mem_union_left _ (Finset.mem_image.mpr ⟨e, he, rfl⟩)

omit [Fintype V] in
theorem addedEdgeOn_mem (Q : KGraph (n+3) V) (R : Finset (Pair V))
    (p : Pair V) (hp : p ∈ R) :
    tupleEdge (edgeEmbedding (n := n) p) ∈ (graphOn Q R).edges :=
  Finset.mem_union_right _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)

omit [Fintype V] in
/-- Any homomorphism of the selected extension separates the endpoints of
each selected pair. -/
theorem hom_ne_on_selected {U : Type*} (Q : KGraph (n+3) V)
    (R : Finset (Pair V)) (G : KGraph (n+3) U)
    (f : KGraph.Hom (graphOn Q R) G) (p : Pair V) (hp : p ∈ R) :
    f (oldEmbedding p.val.1) ≠ f (oldEmbedding p.val.2) := by
  intro h
  have hx : oldEmbedding p.val.1 ∈ tupleEdge (edgeEmbedding (n := n) p) :=
    mem_tupleEdge.mpr ⟨0, rfl⟩
  have hy : oldEmbedding p.val.2 ∈ tupleEdge (edgeEmbedding (n := n) p) :=
    mem_tupleEdge.mpr ⟨1, rfl⟩
  exact p.property (oldEmbedding.injective
    (f.injective_on_edge (addedEdgeOn_mem Q R p hp) hx hy h))

omit [Fintype V] in
theorem homIntegrand_glue_pos_on (W : Hypergraphon (n+3) Ω)
    (Q : KGraph (n+3) V) (R : Finset (Pair V)) (x : GlueSpace n V Ω)
    (hQ : 0 < W.homIntegrand Q x.1.1)
    (hnew : ∀ p ∈ R, 0 < completionIntegrand W p (x.1.1, x.1.2 p)) :
    0 < W.homIntegrand (graphOn Q R) (glue x) := by
  apply (homIntegrand_pos_iff W (graphOn Q R) (glue x)).mpr
  intro e he
  rcases Finset.mem_union.mp he with he | he
  · obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp he
    have heq := W.edgeValue_restrict oldEmbedding ⟨d, Q.uniform d hd⟩ (glue x)
    rw [restrict_glue_old] at heq
    have hp := (homIntegrand_pos_iff W Q x.1.1).mp hQ d hd
    rw [heq] at hp
    simpa only [Finset.map_eq_image] using hp
  · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    rw [W.edgeValue_eq_of_enumeration _ (edgeEmbedding p) rfl, restrict_glue_edge]
    exact hnew p hp

def completionIntegrandOn (W : Hypergraphon (n+3) Ω) (R : Finset (Pair V))
    (p : Pair V) (x : Coordinates (n+3) V Ω × PairCompletion (n+1) Ω) : ℝ :=
  if p ∈ R then completionIntegrand W p x else 1

omit [Fintype V] in
theorem measurable_completionIntegrandOn (W : Hypergraphon (n+3) Ω)
    (R : Finset (Pair V)) (p : Pair V) :
    Measurable (completionIntegrandOn W R p) := by
  change Measurable (fun x => if p ∈ R then completionIntegrand W p x else 1)
  by_cases hp : p ∈ R
  · simpa only [ite_eq_left hp] using measurable_completionIntegrand W p
  · simp only [ite_eq_right hp]
    exact measurable_const

omit [Fintype V] in
theorem completionIntegrandOn_range (W : Hypergraphon (n+3) Ω)
    (R : Finset (Pair V)) (p : Pair V)
    (x : Coordinates (n+3) V Ω × PairCompletion (n+1) Ω) :
    0 ≤ completionIntegrandOn W R p x ∧ completionIntegrandOn W R p x ≤ 1 := by
  by_cases hp : p ∈ R
  · exact by simpa only [completionIntegrandOn, ite_eq_left hp, completionIntegrand] using
      And.intro (W.nonneg _) (W.le_one _)
  · simp only [completionIntegrandOn, ite_eq_right hp, zero_le_one, le_refl, and_self]

def extensionProductOn (W : Hypergraphon (n+3) Ω) (Q : KGraph (n+3) V)
    (R : Finset (Pair V)) : CoreSpace n V Ω → ℝ :=
  extensionIntegrand (W.homIntegrand Q) (completionIntegrandOn W R)

theorem measurable_extensionProductOn (W : Hypergraphon (n+3) Ω)
    (Q : KGraph (n+3) V) (R : Finset (Pair V)) :
    Measurable (extensionProductOn W Q R) := by
  apply (W.measurable_homIntegrand Q).comp measurable_fst |>.mul
  exact Finset.measurable_prod _ (fun p _ => (measurable_completionIntegrandOn W R p).comp
    (measurable_fst.prodMk ((measurable_pi_apply p).comp measurable_snd)))

theorem extensionProductOn_range (W : Hypergraphon (n+3) Ω)
    (Q : KGraph (n+3) V) (R : Finset (Pair V)) (x : CoreSpace n V Ω) :
    0 ≤ extensionProductOn W Q R x ∧ extensionProductOn W Q R x ≤ 1 := by
  have hprod0 : 0 ≤ ∏ p : Pair V, completionIntegrandOn W R p (x.1, x.2 p) :=
    Finset.prod_nonneg (fun p _ => (completionIntegrandOn_range W R p _).1)
  have hprod1 : (∏ p : Pair V, completionIntegrandOn W R p (x.1, x.2 p)) ≤ 1 :=
    Finset.prod_le_one₀ (fun p _ => (completionIntegrandOn_range W R p _).1)
      (fun p _ => (completionIntegrandOn_range W R p _).2)
  exact ⟨mul_nonneg (W.homIntegrand_nonneg Q _) hprod0,
    (mul_le_of_le_one_left hprod0 (W.homIntegrand_le_one Q _)).trans hprod1⟩

theorem extensionProductOn_ne_zero_implies_graphOn (W : Hypergraphon (n+3) Ω)
    (Q : KGraph (n+3) V) (R : Finset (Pair V)) (x : GlueSpace n V Ω)
    (hx : extensionProductOn W Q R x.1 ≠ 0) :
    W.homIntegrand (graphOn Q R) (glue x) ≠ 0 := by
  have hh := mul_ne_zero_iff.mp hx
  apply ne_of_gt
  apply homIntegrand_glue_pos_on W Q R x
  · exact lt_of_le_of_ne (W.homIntegrand_nonneg Q _) (Ne.symm hh.1)
  · intro p hp
    have hne := Finset.prod_ne_zero_iff.mp hh.2 p (Finset.mem_univ _)
    simp only [completionIntegrandOn, ite_eq_left hp] at hne
    exact lt_of_le_of_ne (W.nonneg _) (Ne.symm hne)

/-- Positive actual conditional completions at precisely the selected pairs
extend a positive base integral to positive ordinary homomorphism density. -/
theorem homDensity_graphOn_pos (W : Hypergraphon (n+3) Ω)
    (Q : KGraph (n+3) V) (R : Finset (Pair V))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (hν : ∀ i, ν i ≪ μ)
    (hbase : 0 < ∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν)
    (hpairs : ∀ᵐ x : Coordinates (n+3) V Ω ∂coordinateMeasureWith ν, ∀ p ∈ R,
      0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2) (x.2 (pairFace p))) :
    0 < W.homDensity μ (graphOn Q R) := by
  have hext : 0 < ∫ x, extensionProductOn W Q R x ∂coreMeasure μ ν := by
    apply integral_extensionIntegrand_pos (W.measurable_homIntegrand Q)
      (measurable_completionIntegrandOn W R)
      (fun x => ⟨W.homIntegrand_nonneg Q x, W.homIntegrand_le_one Q x⟩)
      (completionIntegrandOn_range W R) hbase
    filter_upwards [hpairs] with x hx
    intro _ p
    by_cases hp : p ∈ R
    · simp only [completionIntegrandOn, ite_eq_left hp]
      exact hx p hp
    · simp [completionIntegrandOn, hp]
  have hfull : 0 < ∫ x : GlueSpace n V Ω, extensionProductOn W Q R x.1 ∂glueMeasure μ ν := by
    simpa only [glueMeasure, integral_fun_fst, probReal_univ, one_smul] using hext
  have hiE : Integrable (fun x : GlueSpace n V Ω => extensionProductOn W Q R x.1)
      (glueMeasure μ ν) :=
    integrable_of_range_unit ((measurable_extensionProductOn W Q R).comp measurable_fst)
      (fun x => extensionProductOn_range W Q R x.1)
  have hm := measurePreserving_glue (n := n) μ ν
  have hiG : Integrable (fun x : GlueSpace n V Ω => W.homIntegrand (graphOn Q R) (glue x))
      (glueMeasure μ ν) := integrable_of_range_unit
    ((W.measurable_homIntegrand (graphOn Q R)).comp hm.measurable)
    (fun _ => ⟨W.homIntegrand_nonneg (graphOn Q R) _, W.homIntegrand_le_one (graphOn Q R) _⟩)
  have hsupport := (integral_pos_iff_support_of_nonneg
    (fun x : GlueSpace n V Ω => (extensionProductOn_range W Q R x.1).1) hiE).mp hfull
  have hfullG : 0 < ∫ x : GlueSpace n V Ω,
      W.homIntegrand (graphOn Q R) (glue x) ∂glueMeasure μ ν := by
    apply (integral_pos_iff_support_of_nonneg
      (fun _ => W.homIntegrand_nonneg (graphOn Q R) _) hiG).mpr
    exact hsupport.trans_le
      (measure_mono (extensionProductOn_ne_zero_implies_graphOn W Q R))
  have heq : (∫ x, W.homIntegrand (graphOn Q R) (glue x) ∂glueMeasure μ ν) =
      ∫ x, W.homIntegrand (graphOn Q R) x ∂coordinateMeasureWith (vertexLaw μ ν) := by
    rw [← hm.map_eq]
    exact (integral_map_of_stronglyMeasurable hm.measurable
      (W.measurable_homIntegrand (graphOn Q R)).stronglyMeasurable).symm
  rw [heq] at hfullG
  by_contra h
  have hz : W.homDensity μ (graphOn Q R) = 0 :=
    le_antisymm (le_of_not_gt h) (W.homDensity_nonneg μ (graphOn Q R))
  have hzero := (integral_eq_zero_iff_of_nonneg (W.homIntegrand_nonneg (graphOn Q R))
    (W.integrable_homIntegrand (graphOn Q R) μ)).mp hz
  have hac : ∀ j, vertexLaw (n := n) μ ν j ≪ μ := by
    intro j
    cases j with
    | inl j => exact hν j
    | inr _ => exact Measure.AbsolutelyContinuous.rfl
  have hzero' := hzero.filter_mono
    (coordinateMeasureWith_absolutelyContinuous μ (vertexLaw μ ν) hac).ae_le
  exact (ne_of_gt hfullG) (integral_eq_zero_of_ae hzero')

end SingletonTransfer.Structure.Hypergraphon.PairAttachment
