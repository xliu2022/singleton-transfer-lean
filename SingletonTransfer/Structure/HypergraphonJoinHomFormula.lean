module

public import SingletonTransfer.Structure.HypergraphonJoinIntegrand
public import SingletonTransfer.Structure.SamplingKernelRelabel

/-!
# The triangular homomorphism formula for the actual measurable join

The kernel-side construction realizes the same finite polynomial on all homomorphism
coordinates as the finite palette join. Its inputs are genuine shared-coordinate
kernel integrals; neither the formula nor representation of a limiting profile is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Palette KGraph
open scoped BigOperators

universe u v
variable {k q : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {V : Type v} [Fintype V] [DecidableEq V]
attribute [local instance] Classical.propDecidable

theorem integral_kernelJoin_homIntegrand_glue (W : Hypergraphon k Ω) (G : KGraph k V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (l : V → Option (Fin q)) :
    (∫ x, (W.kernelJoin q).homIntegrand G
      (kernelJoinGlue ((kernelJoinOptionEquiv q).symm ∘ l) x) ∂coordinateMeasure μ) =
      if NoRepeatedRootLabels G.toPalette l then
        W.homDensity μ (G.induce (rootDataColors l)) else 0 := by
  by_cases hl : NoRepeatedRootLabels G.toPalette l
  · simp_rw [W.kernelJoin_homIntegrand_of_admissible G l hl]
    rw [ite_eq_left hl]
    exact integral_restrict μ _ (W.measurable_homIntegrand _)
  · simp_rw [W.kernelJoin_homIntegrand_of_not_admissible G l hl]
    simp only [ite_eq_right hl, integral_zero]

/-- Every actual homomorphism coordinate is a triangular sum over root labels. -/
theorem kernelJoin_homDensity (W : Hypergraphon k Ω) (G : KGraph k V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) G =
      ∑ l : V → Option (Fin q), if NoRepeatedRootLabels G.toPalette l then
        (∏ v, rootLabelWeight b w (l v)) * W.homDensity μ (G.induce (rootDataColors l))
        else 0 := by
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  rw [homDensity, integral_kernelJoin_split μ b w hb hw _
    ((W.kernelJoin q).integrable_homIntegrand G _)]
  let e : (V → Option (Fin q)) ≃ (V → JoinLabel q) :=
    Equiv.piCongrRight (fun _ => (kernelJoinOptionEquiv q).symm)
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro l _
  have hel : e l = (kernelJoinOptionEquiv q).symm ∘ l := rfl
  rw [hel, integral_kernelJoin_homIntegrand_glue]
  have hwgt : (∏ v, kernelJoinLabelWeight q b w
      (((kernelJoinOptionEquiv q).symm ∘ l) v)) = ∏ v, rootLabelWeight b w (l v) := by
    apply Finset.prod_congr rfl
    intro v _
    change kernelJoinLabelWeight q b w ((kernelJoinOptionEquiv q).symm (l v)) =
      rootLabelWeight b w (l v)
    cases l v <;> rfl
  rw [hwgt]
  split <;> simp_all

/-- Inducing on all vertices preserves the actual kernel homomorphism density. -/
theorem homDensity_induce_univ (W : Hypergraphon k Ω) (G : KGraph k V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homDensity μ (G.induce Finset.univ) = W.homDensity μ G := by
  let e : KGraph.Embedding G (G.induce Finset.univ) :=
    { toFun := fun v => ⟨v, Finset.mem_univ v⟩
      injective := fun _ _ h => congrArg Subtype.val h
      map_edge := by
        intro t ht
        rw [mem_edges_induce, Finset.image_image]
        simpa only [Function.comp_def, Finset.image_id'] using ht }
  exact le_antisymm (W.homDensity_mono_embedding μ e)
    (W.homDensity_mono_embedding μ (G.induceEmbedding Finset.univ))

/-- Restricting every tested vertex to the data region gives exactly the expected data factor. -/
theorem integral_kernelJoin_allData_homIntegrand (W : Hypergraphon k Ω) (G : KGraph k V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (b w : ℝ)
    (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (∫ x : Coordinates k V (KernelJoinVertex q Ω),
      if (fun v => (x.1 v).2) = (fun _ => Sum.inl ())
        then (W.kernelJoin q).homIntegrand G x else 0
      ∂coordinateMeasure (kernelJoinMeasure μ q b w)) =
      b ^ Fintype.card V * W.homDensity μ G := by
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  rw [integral_kernelJoin_label_fiber μ b w hb hw _ _
    ((W.kernelJoin q).integrable_homIntegrand G _)]
  have hl : (fun _ : V => (Sum.inl () : JoinLabel q)) =
      (kernelJoinOptionEquiv q).symm ∘ (fun _ => none) := rfl
  rw [hl, integral_kernelJoin_homIntegrand_glue]
  have hadm : NoRepeatedRootLabels G.toPalette (fun _ => (none : Option (Fin q))) := by
    intro t ht i j r hi
    cases hi
  rw [ite_eq_left hadm]
  have hdata : rootDataColors (fun _ : V => (none : Option (Fin q))) = Finset.univ := by
    ext v
    simp
  rw [hdata, homDensity_induce_univ]
  simp [kernelJoinLabelWeight]

omit [Fintype V] [DecidableEq V] in
theorem homDensity_inducedTest (W : Hypergraphon k Ω) (A : FiniteGraph k)
    (S : Finset (Fin A.1)) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homDensity μ (inducedTest A S).2 = W.homDensity μ (A.2.induce S) := by
  by_cases hS : S = Finset.univ
  · subst S
    rw [inducedTest_univ, homDensity_induce_univ]
  · have he : inducedTest A S =
        (⟨S.card, (A.2.induce S).relabel (Finset.equivFinOfCardEq rfl)⟩ : FiniteGraph k) := by
      unfold inducedTest
      exact ite_eq_right hS
    rw [he]
    exact W.homDensity_relabel _ _ μ

omit [Fintype V] [DecidableEq V] in
/-- The actual homomorphism coordinates of a measurable hypergraphon. -/
def homProfile (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] : HomProfile k :=
  fun A => ⟨W.homDensity μ A.2, W.homDensity_nonneg μ A.2, W.homDensity_le_one μ A.2⟩

omit [Fintype V] [DecidableEq V] in
/-- The real kernel join realizes the continuous triangular profile map. -/
theorem homProfile_kernelJoin (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    let _ := kernelJoinLabelMeasure_probability b w hb hw hmass
    (W.kernelJoin q).homProfile (kernelJoinMeasure μ q b w) =
      joinProfile q b w hb hw hmass (W.homProfile μ) := by
  let := kernelJoinLabelMeasure_probability b w hb hw hmass
  funext A
  apply Subtype.ext
  change (W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) A.2 =
    joinProfileCoordinate q b w (W.homProfile μ) A
  rw [kernelJoin_homDensity _ _ _ _ _ hb hw hmass]
  unfold joinProfileCoordinate
  apply Finset.sum_congr rfl
  intro l _
  simp only [homProfile, homDensity_inducedTest]
  rfl

end SingletonTransfer.Structure.Hypergraphon
