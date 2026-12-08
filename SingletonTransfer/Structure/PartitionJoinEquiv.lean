module

public import SingletonTransfer.Structure.JoinPartitionTransport
public import SingletonTransfer.Structure.JoinLabelMatching
public import SingletonTransfer.Structure.EditEquiv
public import SingletonTransfer.Structure.HomCountCleanup

/-!
# A canonical join on an actual recovered partition

The data vertices and each root class are the original vertex subtypes.
The explicit equivalence below transports their disjoint union back to the
original host without dropping isolated vertices or changing its order.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped symmDiff
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} {I : Type v}
  [Fintype V] [DecidableEq V] [Fintype I] [DecidableEq I]

def partitionVertexEquiv (label : V → Option I) :
    JoinVertex (labelFiber label none) (fun i => labelFiber label (some i)) ≃ V where
  toFun := Sum.elim Subtype.val (fun x => x.2.val)
  invFun x := match h : label x with
    | none => Sum.inl ⟨x, (mem_labelFiber label none x).mpr h⟩
    | some i => Sum.inr ⟨i, ⟨x, (mem_labelFiber label (some i) x).mpr h⟩⟩
  left_inv x := by
    rcases x with d | ⟨i, r⟩
    · have hd := (mem_labelFiber label none d.val).mp d.property
      dsimp only [Sum.elim_inl]
      split <;> simp_all
    · have hr := (mem_labelFiber label (some i) r.val).mp r.property
      dsimp only [Sum.elim_inr]
      split <;> simp_all
      subst_vars
      rfl
  right_inv x := by
    dsimp only
    split <;> rfl

omit [DecidableEq V] [Fintype I] in
@[simp] theorem partitionVertexEquiv_inl (label : V → Option I)
    (d : labelFiber label none) : partitionVertexEquiv label (Sum.inl d) = d.val := rfl

omit [DecidableEq V] [Fintype I] in
@[simp] theorem partitionVertexEquiv_inr (label : V → Option I)
    (i : I) (r : labelFiber label (some i)) :
    partitionVertexEquiv label (Sum.inr ⟨i, r⟩) = r.val := rfl

omit [DecidableEq V] [Fintype I] in
theorem label_partitionVertexEquiv (label : V → Option I)
    (x : JoinVertex (labelFiber label none) (fun i => labelFiber label (some i))) :
    label (partitionVertexEquiv label x) = joinRootLabel x := by
  rcases x with d | ⟨i, r⟩
  · exact (mem_labelFiber label none d.val).mp d.property
  · exact (mem_labelFiber label (some i) r.val).mp r.property

omit [DecidableEq V] [Fintype I] in
theorem joinRootLabel_partitionVertexEquiv_symm (label : V → Option I) :
    joinRootLabel ∘ (partitionVertexEquiv label).symm = label := by
  funext x
  have h := label_partitionVertexEquiv label ((partitionVertexEquiv label).symm x)
  simpa only [Equiv.apply_symm_apply, Function.comp_apply] using h.symm

def partitionDataGraph (label : V → Option I) (B : KGraph k (labelFiber label none)) :
    KGraph k V where
  edges := B.edges.image (fun e => e.image Subtype.val)
  uniform := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact B.uniform s hs

omit [Fintype I] in
theorem embeddedData_partitionVertexEquiv (label : V → Option I)
    (B : KGraph k (labelFiber label none)) :
    (embeddedData B (fun i => labelFiber label (some i))).relabel (partitionVertexEquiv label) =
      partitionDataGraph label B := by
  apply KGraph.ext
  simp only [embeddedData, relabel, partitionDataGraph, Finset.image_image]
  congr 1
  funext s
  rw [Function.comp_apply, Finset.image_image]
  rfl

def partitionJoinOn (label : V → Option I) (B : KGraph k (labelFiber label none)) :
    KGraph k V := partitionJoin label (partitionDataGraph label B)

/-- The recovered partition join really is a relabelled canonical join. -/
theorem canonicalJoin_partitionVertexEquiv (label : V → Option I)
    (B : KGraph k (labelFiber label none)) :
    (canonicalJoin B (fun i => labelFiber label (some i))).relabel (partitionVertexEquiv label) =
      partitionJoinOn label B := by
  rw [canonicalJoin_eq_partitionJoin, ← partitionJoin_relabel,
    joinRootLabel_partitionVertexEquiv_symm, embeddedData_partitionVertexEquiv]
  rfl

omit [Fintype I] in
theorem mem_partitionDataGraph (label : V → Option I) (G : KGraph k V) (e : Finset V) :
    e ∈ (partitionDataGraph label (G.induce (labelFiber label none))).edges ↔
      e ∈ G.edges ∧ ∀ x ∈ e, label x = none := by
  constructor
  · intro he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    refine ⟨(mem_edges_induce G _ s).mp hs, ?_⟩
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact (mem_labelFiber label none y.val).mp y.property
  · rintro ⟨he, hall⟩
    let s : Finset (labelFiber label none) := e.subtype (· ∈ labelFiber label none)
    have hs : s.image Subtype.val = e := by
      ext x
      constructor
      · intro hx
        obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
        exact Finset.mem_subtype.mp hy
      · intro hx
        exact Finset.mem_image.mpr
          ⟨⟨x, (mem_labelFiber label none x).mpr (hall x hx)⟩, Finset.mem_subtype.mpr hx, rfl⟩
    exact Finset.mem_image.mpr ⟨s, (mem_edges_induce G _ s).mpr (hs.symm ▸ he), hs⟩

omit [Fintype I] in
theorem partitionJoinOn_induce (label : V → Option I) (G : KGraph k V) :
    partitionJoinOn label (G.induce (labelFiber label none)) = partitionJoin label G := by
  apply KGraph.ext
  ext e
  simp only [partitionJoinOn, mem_partitionJoin, mem_partitionDataGraph]
  tauto

omit [Fintype I] in
theorem edgeDisagreement_partitionDataGraph (label : V → Option I)
    (B C : KGraph k (labelFiber label none)) :
    edgeDisagreement (partitionDataGraph label B) (partitionDataGraph label C) =
      edgeDisagreement B C := by
  change ((B.edges.image (fun s => s.image Subtype.val)) ∆
    (C.edges.image (fun s => s.image Subtype.val))).card = _
  rw [← Finset.image_symmDiff B.edges C.edges (Finset.image_injective Subtype.val_injective),
    Finset.card_image_of_injective _ (Finset.image_injective Subtype.val_injective)]
  rfl

theorem edgeDisagreement_partitionJoinOn (label : V → Option I)
    (B C : KGraph k (labelFiber label none)) :
    edgeDisagreement (partitionJoinOn label B) (partitionJoinOn label C) =
      edgeDisagreement B C := by
  rw [← canonicalJoin_partitionVertexEquiv, ← canonicalJoin_partitionVertexEquiv,
    edgeDisagreement_relabel, edgeDisagreement_canonicalJoin]

omit [Fintype V] in
theorem edgeDisagreement_eq_sdiff_of_subset (G B : KGraph k V) (h : B.edges ⊆ G.edges) :
    edgeDisagreement G B = (G.edges \ B.edges).card := by
  rw [edgeDisagreement, symmDiff_def, Finset.sdiff_eq_empty_iff_subset.mpr h]
  change ((G.edges \ B.edges) ∪ ∅).card = _
  rw [Finset.union_empty]

end SingletonTransfer.KGraph
