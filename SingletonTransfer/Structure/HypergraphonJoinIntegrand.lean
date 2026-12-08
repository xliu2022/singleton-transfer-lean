module

public import SingletonTransfer.Structure.HypergraphonJoinCoordinates
public import SingletonTransfer.Structure.SamplingKernelRestriction
public import SingletonTransfer.Structure.JoinHomFormula

/-!
# The actual join integrand and the induced data graph

Root labels are checked on every edge of the original graph. Admissible mixed
edges contribute one, repeated-root edges contribute zero, and all-data edges
give exactly the induced data graph with its shared proper-face coordinates.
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

/-- Summand labels and manuscript option labels describe the same finite choice. -/
def kernelJoinOptionEquiv (q : ℕ) : JoinLabel q ≃ Option (Fin q) where
  toFun := sumRootLabel
  invFun := fun l => match l with | none => Sum.inl () | some r => Sum.inr r
  left_inv := by rintro (⟨⟩ | r) <;> rfl
  right_inv := by rintro (⟨⟩ | r) <;> rfl

@[simp] theorem kernelJoinOptionEquiv_symm_eq_inr (l : Option (Fin q)) (r : Fin q) :
    (kernelJoinOptionEquiv q).symm l = Sum.inr r ↔ l = some r := by
  cases l <;> simp [kernelJoinOptionEquiv]

omit [Fintype V] in
theorem edgeEmbedding_mem (e : EdgeSet k V) (i : Fin k) : edgeEmbedding e i ∈ e.val := by
  rw [← tupleEdge_edgeEmbedding e]
  exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩

omit [Fintype V] in
/-- The product on the induced graph is the product of exactly the old edges inside it. -/
theorem homIntegrand_induce_eq (W : Hypergraphon k Ω) (G : KGraph k V) (S : Finset V)
    (x : Coordinates k V Ω) :
    W.homIntegrand (G.induce S) (restrict (Function.Embedding.subtype (· ∈ S)) x) =
      ∏ e : G.edges, if e.val ⊆ S then W.edgeValue ⟨e.val, G.uniform _ e.property⟩ x else 1 := by
  let j := graphEdgeEmbedding (G.induceEmbedding S)
  rw [homIntegrand, ← Finset.prod_filter]
  apply Finset.prod_bij (fun e _ => j e)
  · intro e _
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
    intro v hv
    obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp hv
    exact a.property
  · intro e _ f _ hef
    exact j.injective hef
  · intro e he
    have heS := (Finset.mem_filter.mp he).2
    let t : Finset S := e.val.subtype (· ∈ S)
    have himage : t.image Subtype.val = e.val := by
      ext v
      constructor
      · intro hv
        obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hv
        exact Finset.mem_subtype.mp ha
      · intro hv
        exact Finset.mem_image.mpr ⟨⟨v, heS hv⟩, Finset.mem_subtype.mpr hv, rfl⟩
    have ht : t ∈ (G.induce S).edges := (mem_edges_induce G S t).mpr (himage ▸ e.property)
    refine ⟨⟨t, ht⟩, Finset.mem_univ _, ?_⟩
    exact Subtype.ext himage
  · intro e _
    rw [edgeValue_restrict]
    congr 1
    apply Subtype.ext
    exact Finset.map_eq_image _ _

theorem kernelJoin_labels_distinct_on_edge (G : KGraph k V)
    (l : V → Option (Fin q)) (hl : NoRepeatedRootLabels G.toPalette l)
    (e : G.edges) :
    DistinctRoots (fun i => (kernelJoinOptionEquiv q).symm
      (l (edgeEmbedding ⟨e.val, G.uniform _ e.property⟩ i))) := by
  intro i j r hi hj
  have ht : (edgeEmbedding ⟨e.val, G.uniform _ e.property⟩ : Fin k → V) ∈ G.toPalette.tuples := by
    rw [mem_toPalette, tupleEdge_edgeEmbedding]
    exact e.property
  exact hl _ ht i j r (kernelJoinOptionEquiv_symm_eq_inr _ _ |>.mp hi)
    (kernelJoinOptionEquiv_symm_eq_inr _ _ |>.mp hj)

theorem kernelJoin_edge_hasRoot_iff (l : V → Option (Fin q)) (e : EdgeSet k V) :
    HasRoot (fun i => (kernelJoinOptionEquiv q).symm (l (edgeEmbedding e i))) ↔
      ¬e.val ⊆ rootDataColors l := by
  constructor
  · rintro ⟨i, r, hi⟩ he
    have hn := (mem_rootDataColors l _).mp (he (edgeEmbedding_mem e i))
    have hr := (kernelJoinOptionEquiv_symm_eq_inr _ _).mp hi
    simp [hn] at hr
  · intro h
    obtain ⟨v, hv, hvS⟩ := Finset.not_subset.mp h
    have hn : l v ≠ none := by simpa using hvS
    obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.mp hn
    have hv' : v ∈ tupleEdge (edgeEmbedding e) := by rwa [tupleEdge_edgeEmbedding]
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hv'
    exact ⟨i, r, (kernelJoinOptionEquiv_symm_eq_inr _ _).mpr (hi ▸ hr)⟩

/-- A legal root labelling leaves precisely the induced data-edge product. -/
theorem kernelJoin_homIntegrand_of_admissible (W : Hypergraphon k Ω) (G : KGraph k V)
    (l : V → Option (Fin q)) (hl : NoRepeatedRootLabels G.toPalette l)
    (x : Coordinates k V Ω) :
    (W.kernelJoin q).homIntegrand G
        (kernelJoinGlue ((kernelJoinOptionEquiv q).symm ∘ l) x) =
      W.homIntegrand (G.induce (rootDataColors l))
        (restrict (Function.Embedding.subtype (· ∈ rootDataColors l)) x) := by
  rw [homIntegrand_induce_eq, homIntegrand]
  apply Finset.prod_congr rfl
  intro e _
  change (if HasRoot (fun i => (kernelJoinOptionEquiv q).symm
      (l (edgeEmbedding ⟨e.val, G.uniform _ e.property⟩ i))) then
    (if DistinctRoots (fun i => (kernelJoinOptionEquiv q).symm
      (l (edgeEmbedding ⟨e.val, G.uniform _ e.property⟩ i))) then 1 else 0)
    else W.edgeValue ⟨e.val, G.uniform _ e.property⟩ x) = _
  rw [ite_eq_left (kernelJoin_labels_distinct_on_edge G l hl e), kernelJoin_edge_hasRoot_iff]
  by_cases he : e.val ⊆ rootDataColors l <;> simp [he]

/-- A repeated root in any original edge annihilates the actual join integrand. -/
theorem kernelJoin_homIntegrand_of_not_admissible (W : Hypergraphon k Ω) (G : KGraph k V)
    (l : V → Option (Fin q)) (hl : ¬NoRepeatedRootLabels G.toPalette l)
    (x : Coordinates k V Ω) :
    (W.kernelJoin q).homIntegrand G
      (kernelJoinGlue ((kernelJoinOptionEquiv q).symm ∘ l) x) = 0 := by
  obtain ⟨t, ht, i, j, r, hij, hi, hj⟩ := (not_noRepeatedRootLabels_iff _ _).mp hl
  let e : G.edges := ⟨tupleEdge t, mem_toPalette.mp ht⟩
  let te : Fin k ↪ V := ⟨t, G.toPalette_rainbow t ht⟩
  unfold homIntegrand
  apply Finset.prod_eq_zero (Finset.mem_univ e)
  rw [(W.kernelJoin q).edgeValue_eq_of_enumeration _ te rfl]
  apply W.kernelJoin_value_of_repeated_root _ i j hij r
  · exact (kernelJoinOptionEquiv_symm_eq_inr _ _).mpr hi
  · exact (kernelJoinOptionEquiv_symm_eq_inr _ _).mpr hj

end SingletonTransfer.Structure.Hypergraphon
