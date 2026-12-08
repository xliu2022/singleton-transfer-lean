module

public import SingletonTransfer.Structure.JoinPartitionEdit

/-! The partition form of a canonical join and its transport by vertex bijections. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped symmDiff

universe u v w z t

theorem partitionJoin_relabel {k : ℕ} {V : Type u} {W : Type v} {I : Type w}
    [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (label : V → Option I) (B : KGraph k V) (e : V ≃ W) :
    partitionJoin (label ∘ e.symm) (B.relabel e) = (partitionJoin label B).relabel e := by
  apply KGraph.ext
  ext s
  have hm (t : Finset V) :
      t.image e ∈ (partitionJoin (label ∘ e.symm) (B.relabel e)).edges ↔
        t.image e ∈ ((partitionJoin label B).relabel e).edges := by
    rw [mem_edges_relabel (partitionJoin label B) e t,
      mem_partitionJoin, mem_partitionJoin, mem_edges_relabel B e t,
      Finset.card_image_of_injective _ e.injective,
      rootAdmissible_image label (label ∘ e.symm) e e.injective
        (fun x => by simp) t]
    simp only [Finset.forall_mem_image, Function.comp_apply, Equiv.symm_apply_apply]
  have ht : (s.image e.symm).image e = s := by simp [Finset.image_image]
  simpa only [ht] using hm (s.image e.symm)

variable {k : ℕ} {D : Type u} {E : Type v} {I : Type w} {R : I → Type z} {S : I → Type t}
  [Fintype D] [DecidableEq D] [Fintype E] [DecidableEq E] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]
  [∀ i, Fintype (S i)] [∀ i, DecidableEq (S i)]

def embeddedData (B : KGraph k D) (R : I → Type z) [∀ i, DecidableEq (R i)] :
    KGraph k (JoinVertex D R) where
  edges := B.edges.image (fun e => e.image Sum.inl)
  uniform := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ Sum.inl_injective]
    exact B.uniform s hs

theorem canonicalJoin_eq_partitionJoin (B : KGraph k D) :
    canonicalJoin B R = partitionJoin joinRootLabel (embeddedData B R) := by
  classical
  apply KGraph.ext
  change B.edges.image (fun e => e.image Sum.inl) ∪ joinCrossEdges k D R =
    (B.edges.image (fun e => e.image Sum.inl)).filter (fun e => ∀ x ∈ e, joinRootLabel x = none) ∪
      (Finset.univ.powersetCard k).filter (RootAdmissible joinRootLabel)
  have hfilter : (B.edges.image (fun e => e.image (Sum.inl : D → JoinVertex D R))).filter
      (fun e => ∀ x ∈ e, joinRootLabel x = none) =
      B.edges.image (fun e => e.image Sum.inl) := by
    apply Finset.filter_eq_self.mpr
    intro e he x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨d, _, rfl⟩ := Finset.mem_image.mp hx
    rfl
  rw [hfilter]
  rfl

omit [Fintype D] [Fintype E] [Fintype I] [∀ i, Fintype (R i)] [∀ i, Fintype (S i)] in
theorem embeddedData_relabel (B : KGraph k D) (e : D ≃ E) (f : (Σ i, R i) ≃ (Σ i, S i)) :
    (embeddedData B R).relabel (Equiv.sumCongr e f) = embeddedData (B.relabel e) S := by
  apply KGraph.ext
  change (B.edges.image (fun s => s.image Sum.inl)).image
      (fun s => s.image (Equiv.sumCongr e f)) =
    (B.edges.image (fun s => s.image e)).image (fun s => s.image Sum.inl)
  simp only [Finset.image_image]
  congr 1
  funext s
  simp only [Finset.image_image, Function.comp_def, Equiv.sumCongr_apply, Sum.map_inl]

omit [Fintype D] [Fintype I] [∀ i, Fintype (R i)] in
theorem edgeDisagreement_embeddedData (B C : KGraph k D) :
    edgeDisagreement (embeddedData B R) (embeddedData C R) = edgeDisagreement B C := by
  let f : Finset D → Finset (JoinVertex D R) := fun s => s.image Sum.inl
  have hf : Function.Injective f := Finset.image_injective Sum.inl_injective
  change (B.edges.image f ∆ C.edges.image f).card = (B.edges ∆ C.edges).card
  rw [← Finset.image_symmDiff B.edges C.edges hf, Finset.card_image_of_injective _ hf]

end SingletonTransfer.KGraph
