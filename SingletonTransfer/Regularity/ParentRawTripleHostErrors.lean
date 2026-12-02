module

public import SingletonTransfer.Regularity.ParentRawTripleDecoder
public import SingletonTransfer.Regularity.HostPartitionEnergy
public import SingletonTransfer.Regularity.HostFaceProfileEdits

/-!
# Actual full-host errors of the child-to-parent triple-profile decoder

The old raw partition and new pair hierarchy are evaluated on the same
original host. Outside new crossing triples the decoder retains the old
raw label exactly. Inside a parent-crossing triple, agreement of the old
and repaired pair sources on its actual pairs recovers its old raw label.
Thus every genuine profile error belongs to the pair-error coface union
or to the explicit parent-collision graph, without a discard-domain term.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.FacePartition

open ComplexPartition LocalVertices VertexRefinement PartiteComplex

universe u v w z t s

attribute [local instance] Classical.propDecidable

variable {I : Type u} [LinearOrder I] {V : I → Type w}
  {J : Type v} [Fintype J] {W : J → Type z} {b : ℕ → ℕ} {T : ℕ}
  {Host : Type t} [DecidableEq Host]

/-- Agreement of actual whole-host pair colours recovers the exact old
raw triple profile. No ordering of original host vertices is required. -/
theorem decodeParentTripleProfile_of_host_pair_agreement
    (A : FacePartition 3 I V) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    (Q : Labeling W 2 b) (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T)
    (L L' : Finset Host → Fin T)
    (hOld : ∀ (D : Face 2 I) (y : LocalVertices V D.val),
      (L ((toEdge y).image oldι)).val = (A.label D y).val)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image ((vertexEmbedding τ ι hι).trans oldι)) =
        decode₂ D (Q.topLabel D y))
    (e : Face 3 J) (he : Set.InjOn τ (↑e.val : Set J)) (x : LocalVertices W e.val)
    (hgood : ∀ F : Finset Host, F.card = 2 →
      F ⊆ (toEdge x).image ((vertexEmbedding τ ι hι).trans oldι) → L F = L' F) :
    A.decodeParentTripleProfile τ decode₂ e he (ofAssignment (Q.restrict e.val) x) =
      A.profile (imageFace τ e he) (parentEmbedding τ ι e.val he x) := by
  apply A.decodeParentTripleProfile_of_pair_values τ ι Q decode₂ e he x
  intro D hD
  let Y := parentSubface τ e.val he D hD
  have hY : Y.val ⊆ e.val := parentSubface_subset τ e.val he D hD
  let y : LocalVertices W Y.val := restrict hY x
  let newι := (vertexEmbedding τ ι hι).trans oldι
  have hcard : ((toEdge y).image newι).card = 2 := by
    rw [Finset.card_image_of_injective _ newι.injective, card_toEdge, Y.property]
  have hsubset : (toEdge y).image newι ⊆ (toEdge x).image newι :=
    Finset.image_subset_image (toEdge_restrict_subset hY x)
  have hpair := hgood ((toEdge y).image newι) hcard hsubset
  have hedge := image_toEdge_restrict_parentSubface τ ι hι oldι e.val he D hD x
  calc
    _ = (L' ((toEdge y).image newι)).val := (congrArg Fin.val (hNew Y y)).symm
    _ = (L ((toEdge y).image newι)).val := congrArg Fin.val hpair.symm
    _ = _ := by
      rw [← hedge]
      exact hOld D (restrict hD (parentEmbedding τ ι e.val he x))

omit [Fintype J] in
/-- The old raw patch reads exactly the parent face and raw profile on
an actual parent-crossing child triple in any original host. -/
theorem patchHostFacePartition_parent_crossing
    (A : FacePartition 3 I V) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    {Outside : Type s} (outside : Finset Host → Outside)
    (e : Face 3 J) (he : Set.InjOn τ (↑e.val : Set J)) (x : LocalVertices W e.val) :
    patchHostFacePartition oldι outside A.profile
        ((toEdge x).image ((vertexEmbedding τ ι hι).trans oldι)) =
      Sum.inr ⟨imageFace τ e he, A.profile (imageFace τ e he)
        (parentEmbedding τ ι e.val he x)⟩ := by
  have hedge : (toEdge (parentEmbedding τ ι e.val he x)).image oldι =
      (toEdge x).image ((vertexEmbedding τ ι hι).trans oldι) := by
    rw [toEdge_parentEmbedding, Finset.image_image]
    rfl
  rw [← hedge]
  exact patchPartition_apply (hostAssignmentEmbedding oldι) outside
    (fun y : Σ E : Face 3 I, LocalVertices V E.val =>
      (⟨y.1, A.profile y.1 y.2⟩ : Σ E : Face 3 I, A.Profile E))
    ⟨imageFace τ e he, parentEmbedding τ ι e.val he x⟩

variable [Fintype Host] [∀ j, Fintype (W j)]

/-- Every actual full-host triple-profile error belongs to an actual
pair-error coface or a parent-collision triple. Outside the new child
assignment image the same decoder preserves the entire old raw patch. -/
theorem changedLabels_parentRawProfileDecoder_subset
    (A : FacePartition 3 I V) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (hι : Function.Injective (vertexMap τ ι)) (oldι : Sigma V ↪ Host)
    {Outside : Type s} (outside : Finset Host → Outside)
    (Q : Labeling W 2 b) (decode₂ : ∀ _D : Face 2 J, Fin (b 2) → Fin T)
    (L L' : Finset Host → Fin T)
    (hOld : ∀ (D : Face 2 I) (y : LocalVertices V D.val),
      (L ((toEdge y).image oldι)).val = (A.label D y).val)
    (hNew : ∀ (D : Face 2 J) (y : LocalVertices W D.val),
      L' ((toEdge y).image ((vertexEmbedding τ ι hι).trans oldι)) =
        decode₂ D (Q.topLabel D y)) :
    let newι := (vertexEmbedding τ ι hι).trans oldι
    let raw := patchHostFacePartition oldι outside A.profile
    let decode := fun y : Σ e : Face 3 J, ComplexPartition.Profile e.val 2 b =>
      A.parentRawProfileDecoder τ decode₂ (raw ∅) y.1 y.2
    changedLabels raw (Sum.elim id decode ∘ patchHostHierarchyPartition (k := 3) newι raw Q) ⊆
      (cofaceClosure (sourceEditGraph 2 L L') (by decide : 0 < 3)).edges ∪
        (parentCollisionGraph (W := W) τ 3).edges.image (Finset.image newι) := by
  intro newι raw decode
  change changedLabels raw (Sum.elim id decode ∘ patchPartition (hostAssignmentEmbedding newι)
    raw (fun y : Σ e : Face 3 J, LocalVertices W e.val =>
      ⟨y.1, ofAssignment (Q.restrict y.1.val) y.2⟩)) ⊆ _
  rw [changedLabels_decode_patchPartition]
  intro E hE
  obtain ⟨⟨e, x⟩, hbad, rfl⟩ := Finset.mem_image.mp hE
  have hbad' : raw ((toEdge x).image newι) ≠
      decode ⟨e, ofAssignment (Q.restrict e.val) x⟩ :=
    (mem_changedLabels _ _ _).mp hbad
  by_cases he : Set.InjOn τ (↑e.val : Set J)
  · apply Finset.mem_union_left
    by_contra hnot
    have hgood (F : Finset Host) (hF : F.card = 2)
        (hFE : F ⊆ (toEdge x).image newι) : L F = L' F := by
      by_contra hne
      apply hnot
      apply (mem_cofaceClosure _ (by decide : 0 < 3) _).mpr
      refine ⟨card_embeddedAssignmentEdge newι ⟨e, x⟩, F, ?_, hFE⟩
      exact (mem_sourceEditGraph 2 L L' F).mpr ⟨hF, hne⟩
    have hprofile := A.decodeParentTripleProfile_of_host_pair_agreement τ ι hι oldι
      Q decode₂ L L' hOld hNew e he x hgood
    apply hbad'
    change patchHostFacePartition oldι outside A.profile ((toEdge x).image newι) =
      A.parentRawProfileDecoder τ decode₂ (raw ∅) e (ofAssignment (Q.restrict e.val) x)
    rw [A.patchHostFacePartition_parent_crossing τ ι hι oldι outside e he x,
      A.parentRawProfileDecoder_crossing τ decode₂ (raw ∅) e he _, hprofile]
  · apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨toEdge x, ?_, rfl⟩
    apply (toEdge_mem_partiteGraph _ e x).mpr
    simp only [VertexRefinement.ParentCrossing, he, ite_false, Finset.mem_univ]

end SingletonTransfer.Regularity.FacePartition
