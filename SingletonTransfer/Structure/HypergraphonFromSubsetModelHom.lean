module

public import SingletonTransfer.Structure.HypergraphonFromSubsetModel
public import SingletonTransfer.Structure.NonemptyHypergraphonRestriction
public import SingletonTransfer.Structure.SamplingKernelRestriction
public import SingletonTransfer.Structure.ArrayGraphEvents

/-!
# Finite hom densities of the actual subset-model hypergraphon

The proper-face uniforms are shared exactly as in the original subset
model. Only the independent full-edge uniforms are integrated separately.
This proves the finite graph moment identity for the actual hypergraphon,
including isolated vertices and every positive rank.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray.SubsetArrayModel

open MeasureTheory Function
open scoped unitInterval BigOperators

variable {k : ℕ} {V : Type*}

/-- The complete local edge input is exactly the original nonempty-coordinate
array with the specified empty coordinate restored. -/
theorem completeEdgeInput_eq_addEmpty (a : I)
    (p : Hypergraphon.SampleSpace k (Fin k) I) :
    completeEdgeInput a p.1 (p.2 ⟨Finset.univ, by simp⟩) =
      addEmpty a (Hypergraphon.nonemptyCoordinates p) := by
  classical
  funext e
  by_cases hpos : 0 < e.val.card
  · change completeEdgeInput a p.1 (p.2 ⟨Finset.univ, by simp⟩) e =
      addEmpty a (Hypergraphon.nonemptyCoordinates p)
        (nonemptyFaceEmbedding ⟨e.val, hpos, e.property⟩)
    rw [addEmpty_nonemptyFace]
    by_cases ht : e.val.card = k
    · rw [completeEdgeInput_of_full _ _ _ _ (by omega) ht,
        Hypergraphon.nonemptyCoordinates_of_full _ _ ht]
      apply congrArg p.2
      apply Subtype.ext
      exact (Finset.eq_of_subset_of_card_le (Finset.subset_univ e.val)
        (by simpa using ht.ge)).symm
    · by_cases hs : e.val.card = 1
      · rw [completeEdgeInput_of_singleton _ _ _ _ ht hs,
          Hypergraphon.nonemptyCoordinates_of_singleton _ _ ht hs]
        rfl
      · have hlo : 2 ≤ e.val.card := by omega
        have hhi : e.val.card < k := by have he := e.property; omega
        rw [completeEdgeInput_of_aux _ _ _ _ ⟨hlo, hhi⟩,
          Hypergraphon.nonemptyCoordinates_of_aux _ _ hlo hhi]
  · have hzero : e.val.card = 0 := by omega
    rw [completeEdgeInput_of_zero _ _ _ _ hzero]
    unfold addEmpty
    rw [dite_eq_right hpos]

/-- Restricting the actual full coordinate sample to an edge produces
precisely the input used to define its hypergraphon value. -/
theorem coordinatesAlong_completeEdgeInput [DecidableEq V] (a : I)
    (e : Hypergraphon.EdgeSet k V) (p : Hypergraphon.SampleSpace k V I) :
    coordinatesAlong (show k ≤ k from le_rfl) (Hypergraphon.edgeEmbedding e)
        (addEmpty a (Hypergraphon.nonemptyCoordinates p)) =
      completeEdgeInput a (Hypergraphon.restrict (Hypergraphon.edgeEmbedding e) p.1)
        (p.2 e) := by
  classical
  change relabel (Hypergraphon.edgeEmbedding e)
      (addEmpty a (Hypergraphon.nonemptyCoordinates p)) = _
  rw [relabel_addEmpty, ← Hypergraphon.nonemptyCoordinates_restrictSample,
    ← completeEdgeInput_eq_addEmpty]
  have he : Hypergraphon.mapSampleEdge (Hypergraphon.edgeEmbedding e)
      (⟨Finset.univ, by simp⟩ : Hypergraphon.EdgeSet k (Fin k)) = e := by
    apply Subtype.ext
    change Finset.univ.map (Hypergraphon.edgeEmbedding e) = e.val
    rw [Finset.map_eq_image]
    exact Hypergraphon.tupleEdge_edgeEmbedding e
  change completeEdgeInput a _ (p.2
      (Hypergraphon.mapSampleEdge (Hypergraphon.edgeEmbedding e)
        (⟨Finset.univ, by simp⟩ : Hypergraphon.EdgeSet k (Fin k)))) = _
  rw [he]
  rfl

/-- Every full-edge output of the frozen subset model uses exactly that
edge's actual uniform coin and the shared proper-face coordinates. -/
theorem frozenSample_edge [DecidableEq V] (M : SubsetArrayModel k Bool) (a : I)
    (e : Hypergraphon.EdgeSet k V) (p : Hypergraphon.SampleSpace k V I) :
    M.frozenSample a (Hypergraphon.nonemptyCoordinates p) ⟨e.val, e.property.le⟩ =
      M.value k le_rfl
        (completeEdgeInput a (Hypergraphon.restrict (Hypergraphon.edgeEmbedding e) p.1)
          (p.2 e)) := by
  rw [frozenSample, M.sample_apply_of_enumeration _ _ le_rfl
    (Hypergraphon.edgeEmbedding e) (Hypergraphon.tupleEdge_edgeEmbedding e)]
  rw [coordinatesAlong_completeEdgeInput]

/-- The genuine product of required edge-color indicators on the full
sample space, before any full-face coordinate has been integrated. -/
def frozenGraphIndicator [DecidableEq V] (M : SubsetArrayModel k Bool) (a : I)
    (G : KGraph k V) (p : Hypergraphon.SampleSpace k V I) : ℝ :=
  ∏ e : G.edges, M.edgeIndicator a
    (Hypergraphon.restrict
      (Hypergraphon.edgeEmbedding ⟨e.val, G.uniform e.val e.property⟩) p.1)
    (p.2 ⟨e.val, G.uniform e.val e.property⟩)

theorem measurable_frozenGraphIndicator [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V) :
    Measurable (M.frozenGraphIndicator a G) := by
  classical
  apply Finset.measurable_prod Finset.univ
  intro e _
  exact (M.measurable_edgeIndicator a).comp
    (((Hypergraphon.measurable_restrict _).comp measurable_fst).prodMk
      ((measurable_pi_apply (⟨e.val, G.uniform e.val e.property⟩ :
        Hypergraphon.EdgeSet k V)).comp measurable_snd))

theorem frozenGraphIndicator_range [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V)
    (p : Hypergraphon.SampleSpace k V I) :
    0 ≤ M.frozenGraphIndicator a G p ∧ M.frozenGraphIndicator a G p ≤ 1 := by
  classical
  constructor
  · exact Finset.prod_nonneg (fun _ _ => M.edgeIndicator_nonneg a _ _)
  · exact Finset.prod_le_one₀ (fun _ _ => M.edgeIndicator_nonneg a _ _)
      (fun _ _ => M.edgeIndicator_le_one a _ _)

theorem integrable_frozenGraphIndicator [Fintype V] [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V) :
    Integrable (M.frozenGraphIndicator a G)
      (Hypergraphon.sampleMeasure (volume : Measure I)) :=
  Sampling.integrable_of_range_unit (M.measurable_frozenGraphIndicator a G)
    (M.frozenGraphIndicator_range a G)

/-- The true independent full-edge coins give the product of the actual
kernel values, while every shared proper face remains fixed. -/
theorem integral_frozenGraphIndicator_coins [Fintype V] [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V)
    (x : Hypergraphon.Coordinates k V I) :
    (∫ coins, M.frozenGraphIndicator a G (x, coins)
      ∂Measure.pi (fun _ : Hypergraphon.EdgeSet k V => (volume : Measure I))) =
      (M.toHypergraphon a).homIntegrand G x := by
  classical
  let j : G.edges ↪ Hypergraphon.EdgeSet k V :=
    ⟨fun e => ⟨e.val, G.uniform e.val e.property⟩, by
      intro e f h
      apply Subtype.ext
      exact congrArg (fun t : Hypergraphon.EdgeSet k V => t.val) h⟩
  let g : (G.edges → I) → ℝ := fun coins =>
    ∏ e : G.edges, M.edgeIndicator a
      (Hypergraphon.restrict (Hypergraphon.edgeEmbedding (j e)) x) (coins e)
  have hg : Measurable g := by
    apply Finset.measurable_prod Finset.univ
    intro e _
    exact (M.measurable_edgeIndicator a).comp
      (measurable_const.prodMk (measurable_pi_apply e))
  change (∫ coins, g (fun e => coins (j e))
    ∂Measure.pi (fun _ : Hypergraphon.EdgeSet k V => (volume : Measure I))) = _
  rw [Sampling.integral_coordinateRestriction _ j hg]
  dsimp only [g]
  rw [integral_fintype_prod_eq_prod (fun e (t : I) =>
    M.edgeIndicator a (Hypergraphon.restrict (Hypergraphon.edgeEmbedding (j e)) x) t)]
  rfl

/-- Integrating the complete actual color event gives exactly the
homomorphism density of the constructed hypergraphon. -/
theorem integral_frozenGraphIndicator [Fintype V] [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V) :
    (∫ p, M.frozenGraphIndicator a G p
      ∂Hypergraphon.sampleMeasure (volume : Measure I)) =
      (M.toHypergraphon a).homDensity (volume : Measure I) G := by
  rw [Hypergraphon.sampleMeasure,
    integral_prod _ (M.integrable_frozenGraphIndicator a G)]
  simp_rw [M.integral_frozenGraphIndicator_coins a G]
  rfl

/-- Pointwise identification with the ordinary all-edges event of the
original frozen subset array. -/
theorem frozenGraphIndicator_eq_allEdgesIndicator [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V)
    (p : Hypergraphon.SampleSpace k V I) :
    M.frozenGraphIndicator a G p =
      allEdgesIndicator G (M.frozenSample a (Hypergraphon.nonemptyCoordinates p)) := by
  classical
  apply Finset.prod_congr rfl
  intro e _
  rw [M.frozenSample_edge a (⟨e.val, G.uniform e.val e.property⟩ :
    Hypergraphon.EdgeSet k V) p]
  rfl

/-- Every finite homomorphism density is exactly the probability of its
actual all-edges event under the original frozen subset-model law.
No representation or moment-matching hypothesis enters this identity. -/
theorem toHypergraphon_homDensity_eq_frozenSampleLaw [Fintype V] [DecidableEq V]
    (M : SubsetArrayModel k Bool) (a : I) (G : KGraph k V) :
    (M.toHypergraphon a).homDensity (volume : Measure I) G =
      (M.frozenSampleLaw a V).real (allEdgesTrue G) := by
  have hF := M.measurable_frozenSample_section (V := V) a
  have hG := measurable_allEdgesIndicator G
  calc
    (M.toHypergraphon a).homDensity (volume : Measure I) G =
        ∫ p, M.frozenGraphIndicator a G p
          ∂Hypergraphon.sampleMeasure (volume : Measure I) :=
      (M.integral_frozenGraphIndicator a G).symm
    _ = ∫ p, allEdgesIndicator G
        (M.frozenSample a (Hypergraphon.nonemptyCoordinates p))
          ∂Hypergraphon.sampleMeasure (volume : Measure I) :=
      integral_congr_ae (Filter.Eventually.of_forall
        (M.frozenGraphIndicator_eq_allEdgesIndicator a G))
    _ = ∫ u, allEdgesIndicator G (M.frozenSample a u) ∂nonemptyUniform k V := by
      rw [← Hypergraphon.nonemptyCoordinates_map]
      exact (integral_map_of_stronglyMeasurable
        Hypergraphon.measurable_nonemptyCoordinates (hG.comp hF).stronglyMeasurable).symm
    _ = ∫ x, allEdgesIndicator G x ∂M.frozenSampleLaw a V :=
      (integral_map_of_stronglyMeasurable hF hG.stronglyMeasurable).symm
    _ = (M.frozenSampleLaw a V).real (allEdgesTrue G) :=
      integral_allEdgesIndicator G (M.frozenSampleLaw a V)

end SingletonTransfer.Structure.ExchangeableArray.SubsetArrayModel
