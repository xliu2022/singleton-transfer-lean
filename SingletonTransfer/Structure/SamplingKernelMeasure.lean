module

public import SingletonTransfer.Structure.SamplingKernelRestriction
public import SingletonTransfer.Palette.CopyCounts

/-!
# The actual random sample and homomorphism indicators

Fresh edge coins turn a product of kernel edge values into the probability
that all prescribed edges occur. Injective maps of vertex labels therefore
have exactly the original hypergraphon homomorphism probability.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Set Filter
open scoped ENNReal BigOperators unitInterval

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

/-- The integral of a uniform threshold coin equals its success probability. -/
theorem integral_uniform_coin {p : ℝ} (hp : 0 ≤ p ∧ p ≤ 1) :
    (∫ u : I, if (u : ℝ) < p then (1 : ℝ) else 0) = p := by
  let q : I := ⟨p, hp⟩
  have heq : (fun u : I => if (u : ℝ) < p then (1 : ℝ) else 0) =
      (Iio q).indicator (fun _ => 1) := by
    ext u
    by_cases hu : (u : ℝ) < p
    · have hu' : u < q := hu
      simp [Set.indicator, hu, hu']
    · have hu' : ¬u < q := hu
      simp [Set.indicator, hu, hu']
  rw [heq, integral_indicator measurableSet_Iio, setIntegral_const]
  simp [measureReal_def, unitInterval.volume_Iio, q, hp.1]

/-- The edge indicator also accepts sets of the wrong cardinality; those sets
are never edges in the sampled uniform hypergraph. -/
def sampleEdgeIndicator (W : Hypergraphon k Ω) (e : Finset V)
    (x : SampleSpace k V Ω) : ℝ :=
  if he : e.card = k then
    if (x.2 ⟨e, he⟩ : ℝ) < W.edgeValue ⟨e, he⟩ x.1 then 1 else 0
  else 0

theorem sampleEdgeIndicator_eq (W : Hypergraphon k Ω) (e : Finset V)
    (x : SampleSpace k V Ω) :
    W.sampleEdgeIndicator e x = if e ∈ (W.sampleGraph x).edges then 1 else 0 := by
  classical
  by_cases he : e.card = k
  · simp only [sampleEdgeIndicator, dite_eq_left he, W.mem_sampleGraph_iff x ⟨e, he⟩]
  · have hn : e ∉ (W.sampleGraph x).edges := fun h => he ((W.sampleGraph x).uniform e h)
    simp [sampleEdgeIndicator, he, hn]

omit [Fintype V] [DecidableEq V] in
theorem measurable_sampleEdgeIndicator (W : Hypergraphon k Ω) (e : Finset V) :
    Measurable (W.sampleEdgeIndicator e) := by
  classical
  unfold sampleEdgeIndicator
  split_ifs with he
  ·
    apply measurable_const.ite _ measurable_const
    exact measurableSet_lt
      (measurable_subtype_coe.comp
        ((measurable_pi_apply (⟨e, he⟩ : EdgeSet k V)).comp measurable_snd))
      ((W.measurable_edgeValue ⟨e, he⟩).comp measurable_fst)
  · exact measurable_const

theorem sampleEdgeIndicator_range (W : Hypergraphon k Ω) (e : Finset V)
    (x : SampleSpace k V Ω) :
    0 ≤ W.sampleEdgeIndicator e x ∧ W.sampleEdgeIndicator e x ≤ 1 := by
  classical
  rw [sampleEdgeIndicator_eq]
  split_ifs <;> norm_num

/-- Indicator that this particular vertex map preserves every required edge. -/
def homMapIndicator (W : Hypergraphon k Ω) (A : KGraph k U) (f : U → V)
    (x : SampleSpace k V Ω) : ℝ :=
  ∏ e : A.edges, W.sampleEdgeIndicator (e.val.image f) x

theorem homMapIndicator_eq (W : Hypergraphon k Ω) (A : KGraph k U) (f : U → V)
    (x : SampleSpace k V Ω) :
    W.homMapIndicator A f x =
      if ∀ e ∈ A.edges, e.image f ∈ (W.sampleGraph x).edges then 1 else 0 := by
  classical
  simp only [homMapIndicator, sampleEdgeIndicator_eq, Fintype.prod_boole, Subtype.forall]

omit [Fintype U] [DecidableEq U] [Fintype V] in
theorem measurable_homMapIndicator (W : Hypergraphon k Ω) (A : KGraph k U) (f : U → V) :
    Measurable (W.homMapIndicator A f) :=
  Finset.measurable_prod Finset.univ (fun e _ => W.measurable_sampleEdgeIndicator (e.val.image f))

theorem homMapIndicator_range (W : Hypergraphon k Ω) (A : KGraph k U) (f : U → V)
    (x : SampleSpace k V Ω) :
    0 ≤ W.homMapIndicator A f x ∧ W.homMapIndicator A f x ≤ 1 := by
  classical
  rw [homMapIndicator_eq]
  split_ifs <;> norm_num

theorem integrable_homMapIndicator (W : Hypergraphon k Ω) (A : KGraph k U) (f : U → V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    Integrable (W.homMapIndicator A f) (sampleMeasure μ) :=
  integrable_of_range_unit (W.measurable_homMapIndicator A f) (W.homMapIndicator_range A f)

/-- Agreement with the homomorphism indicator in the finite-graph library. -/
theorem homMapIndicator_eq_palette_indicator (W : Hypergraphon k Ω)
    (A : KGraph k U) (f : U → V) (x : SampleSpace k V Ω) :
    W.homMapIndicator A f x =
      WeightedKernel.indicator (Palette.homFunctions A.toPalette (W.sampleGraph x).toPalette) f := by
  classical
  have hiff : (∀ e ∈ A.edges, e.image f ∈ (W.sampleGraph x).edges) ↔
      f ∈ Palette.homFunctions A.toPalette (W.sampleGraph x).toPalette := by
    rw [Palette.mem_homFunctions]
    exact ⟨fun h => (KGraph.Hom.toPalette (⟨f, h⟩ : KGraph.Hom A (W.sampleGraph x))).map_tuple,
      fun h => (KGraph.Hom.ofPalette (⟨f, h⟩ : Palette.Hom A.toPalette
        (W.sampleGraph x).toPalette)).map_edge⟩
  rw [homMapIndicator_eq]
  simp only [WeightedKernel.indicator, hiff]
  split_ifs <;> rfl

/-- Distinct required source edges use distinct fresh target edge coins. -/
def mappedEdgeCoinEmbedding (A : KGraph k U) (f : U ↪ V) : A.edges ↪ EdgeSet k V where
  toFun e := ⟨e.val.image f, by
    rw [Finset.card_image_of_injective _ f.injective]
    exact A.uniform e.val e.property⟩
  inj' := by
    intro e d h
    exact Subtype.ext (Finset.image_injective f.injective (congrArg Subtype.val h))

omit [Fintype U] [DecidableEq U] [Fintype V] in
theorem homMapIndicator_injective (W : Hypergraphon k Ω) (A : KGraph k U) (f : U ↪ V)
    (x : SampleSpace k V Ω) :
    W.homMapIndicator A f x = ∏ e : A.edges,
      if (x.2 (mappedEdgeCoinEmbedding A f e) : ℝ) <
        W.edgeValue (mappedEdgeCoinEmbedding A f e) x.1 then 1 else 0 := by
  apply Finset.prod_congr rfl
  intro e _
  have he : (e.val.image f).card = k :=
    (Finset.card_image_of_injective e.val f.injective).trans (A.uniform e.val e.property)
  change W.sampleEdgeIndicator (e.val.image f) x =
    if (x.2 ⟨e.val.image f, he⟩ : ℝ) < W.edgeValue ⟨e.val.image f, he⟩ x.1 then 1 else 0
  simp only [sampleEdgeIndicator, dite_eq_left he]

omit [Fintype U] in
/-- Conditional on the shared proper-face coordinates, integration over fresh
edge coins gives exactly the product of required edge probabilities. -/
theorem integral_homMapIndicator_coins (W : Hypergraphon k Ω) (A : KGraph k U)
    (f : U ↪ V) (x : Coordinates k V Ω) :
    (∫ coins, W.homMapIndicator A f (x, coins)
      ∂Measure.pi (fun _ : EdgeSet k V => (volume : Measure I))) =
      W.homIntegrand A (restrict f x) := by
  classical
  let j := mappedEdgeCoinEmbedding A f
  let g : (A.edges → I) → ℝ := fun coins =>
    ∏ e : A.edges, if (coins e : ℝ) < W.edgeValue (j e) x then 1 else 0
  have hg : Measurable g := by
    apply Finset.measurable_prod Finset.univ
    intro e _
    exact measurable_const.ite
      (measurableSet_lt (measurable_subtype_coe.comp (measurable_pi_apply e)) measurable_const)
      measurable_const
  have heq : (fun coins => W.homMapIndicator A f (x, coins)) =
      fun coins => g (fun e => coins (j e)) := by
    funext coins
    exact homMapIndicator_injective W A f (x, coins)
  rw [heq, integral_coordinateRestriction _ j hg]
  dsimp only [g]
  rw [integral_fintype_prod_eq_prod
    (fun e (coin : I) => if (coin : ℝ) < W.edgeValue (j e) x then (1 : ℝ) else 0)]
  apply Finset.prod_congr rfl
  intro e _
  rw [integral_uniform_coin (p := W.edgeValue (j e) x) ⟨W.nonneg _, W.le_one _⟩,
    edgeValue_restrict]
  congr 1
  apply Subtype.ext
  exact (Finset.map_eq_image _ _).symm

/-- Every injective assignment of source labels has exactly the hypergraphon
homomorphism probability. This is the core first-moment identity. -/
theorem integral_homMapIndicator_of_injective (W : Hypergraphon k Ω) (A : KGraph k U)
    (f : U ↪ V) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∫ x, W.homMapIndicator A f x ∂sampleMeasure μ) = W.homDensity μ A := by
  rw [sampleMeasure, integral_prod _ (W.integrable_homMapIndicator A f μ)]
  simp_rw [integral_homMapIndicator_coins]
  exact integral_restrict μ f (W.measurable_homIntegrand A)

end SingletonTransfer.Structure.Hypergraphon
