module

public import SingletonTransfer.Structure.MultiColorabilityDensity
public import SingletonTransfer.Structure.ZeroClassSampling

/-!
# Small actual samples and the number of positive pair classes

Finite forbidden densities and positive conditional pair probabilities force
the number of simultaneously exposed vertices to be at most the template
order.  All pair attachments and their positive densities are actual graphs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory Sampling KGraph Palette Filter
open scoped unitInterval

attribute [local instance] Classical.propDecidable

universe u v w
variable {ι : Type u} {m : ℕ} {Ω : Type v} [MeasurableSpace Ω]
variable {V : Type w} [Fintype V] [DecidableEq V]

namespace Hypergraphon

theorem exists_template_hom_of_pos
    (T : ι → KGraph 3 (Fin m)) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (G : KGraph 3 V) (hn : Fintype.card V ≤ MultiColorability.bound m)
    (hpos : 0 < W.homDensity μ G) :
    ∃ i, Nonempty (KGraph.Hom G (T i)) := by
  let e := Fintype.equivFin V
  let Q := G.relabel e
  by_contra hnot
  have hQ : ¬ ∃ i, Nonempty (KGraph.Hom Q (T i)) := by
    rintro ⟨i, ⟨f⟩⟩
    exact hnot ⟨i, ⟨f.comp (G.relabelEmbedding e).toHom⟩⟩
  let j := MultiColorability.indexOf T Q hn hQ
  have hz : W.homDensity μ Q = 0 := hF j
  rw [W.homDensity_relabel G e μ] at hz
  exact (ne_of_gt hpos) hz

namespace PairAttachment

theorem card_vertex_le_square (_Q : KGraph 3 V) :
    Fintype.card (Vertex 0 V) ≤ Fintype.card V + (Fintype.card V)^2 := by
  have hp := Fintype.card_le_of_injective (fun p : Pair V => p.val) Subtype.val_injective
  simp only [Fintype.card_prod] at hp
  simpa only [Vertex, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
    Nat.zero_add, mul_one, pow_two] using Nat.add_le_add_left hp (Fintype.card V)

theorem hom_injective_on_old (Q : KGraph 3 V) (G : KGraph 3 (Fin m))
    (f : KGraph.Hom (graph Q) G) :
    Function.Injective (fun x : V => f (oldEmbedding x)) := by
  intro x y hxy
  by_contra hne
  let p : Pair V := ⟨(x,y), hne⟩
  have hx : oldEmbedding x ∈ tupleEdge (edgeEmbedding (n := 0) p) :=
    mem_tupleEdge.mpr ⟨0, rfl⟩
  have hy : oldEmbedding y ∈ tupleEdge (edgeEmbedding (n := 0) p) :=
    mem_tupleEdge.mpr ⟨1, rfl⟩
  exact hne (oldEmbedding.injective (f.injective_on_edge (addedEdge_mem Q p) hx hy hxy))

end PairAttachment

/-- The actual graph on the exposed vertices and their private pair completions
would be a small forbidden graph if there were too many exposed vertices. -/
theorem card_le_of_positive_pairs
    (T : ι → KGraph 3 (Fin m)) (W : Hypergraphon 3 Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hF : ∀ i, W.homDensity μ (MultiColorability.family T i) = 0)
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)]
    (hν : ∀ i, ν i ≪ μ) (hn : Fintype.card V ≤ m+1)
    (hpairs : ∀ᵐ x : Coordinates 3 V Ω ∂coordinateMeasureWith ν,
      ∀ p : PairAttachment.Pair V,
        0 < W.conditionalPairDensity μ (x.1 p.val.1) (x.1 p.val.2)
          (x.2 (PairAttachment.pairFace p))) : Fintype.card V ≤ m := by
  let Q := KGraph.empty 3 V
  have hbase : 0 < ∫ x, W.homIntegrand Q x ∂coordinateMeasureWith ν := by
    have he (x : Coordinates 3 V Ω) : W.homIntegrand Q x = 1 := by
      apply Finset.prod_eq_one
      intro e _
      exact (Finset.notMem_empty e.val e.property).elim
    simp_rw [he]
    simp
  have hpos := PairAttachment.homDensity_graph_pos W Q μ ν hν hbase hpairs
  have hsmall : Fintype.card (PairAttachment.Vertex 0 V) ≤ MultiColorability.bound m := by
    have hc := PairAttachment.card_vertex_le_square Q
    unfold MultiColorability.bound BoundedColorability.bound
    nlinarith
  obtain ⟨i, ⟨f⟩⟩ := W.exists_template_hom_of_pos T μ hF
    (PairAttachment.graph Q) hsmall hpos
  simpa only [Fintype.card_fin] using
    Fintype.card_le_of_injective (fun x : V => f (PairAttachment.oldEmbedding x))
      (PairAttachment.hom_injective_on_old Q (T i) f)

end Hypergraphon
end SingletonTransfer.Structure
