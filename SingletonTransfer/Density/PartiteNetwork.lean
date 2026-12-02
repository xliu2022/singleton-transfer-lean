module

public import SingletonTransfer.Hypergraph.PartiteCopies
public import SingletonTransfer.Regularity.EmbeddedPartiteGraph
public import SingletonTransfer.Regularity.PartiteEmbedding
public import SingletonTransfer.Regularity.UnaryProfileMass

/-!
# Actual partite relation networks and their weighted copies

Each face relation is an actual finite set of assignments. Its unordered
partite graph has exactly those edges. Full assignments, including isolated
source vertices, correspond to actual prescribed-part embeddings.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.WeightedPartite

open scoped BigOperators
open Regularity Regularity.LocalVertices WeightedKernel Reduced.Sampling

universe u v w
attribute [local instance] Classical.propDecidable

/-- One actual relation for every possible index face. -/
abbrev Network (k : ℕ) (I : Type u) (X : Type v) :=
  ∀ e : Face k I, Finset (e.val → X)

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I]
  {X : Type v} [Fintype X] [DecidableEq X]

/-- All full assignments satisfying the prescribed pattern edges. -/
def copies (F : KGraph k I) (R : Network k I X) : Finset (I → X) :=
  Finset.univ.filter fun x => ∀ e : Face k I, e.val ∈ F.edges →
    (fun i : e.val => x i.val) ∈ R e

@[simp] theorem mem_copies (F : KGraph k I) (R : Network k I X) (x : I → X) :
    x ∈ copies F R ↔ ∀ e : Face k I, e.val ∈ F.edges →
      (fun i : e.val => x i.val) ∈ R e := by
  simp only [copies, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The actual full-copy probability with independent vertex colours. -/
def copyDensity (F : KGraph k I) (R : Network k I X) (μ : X → ℝ) : ℝ :=
  mass (piWeight (fun _ : I => μ)) (copies F R)

/-- Total mass of actual local assignments deleted from the network. -/
def editCost (R S : Network k I X) (μ : X → ℝ) : ℝ :=
  ∑ e, mass (piWeight (fun _ : e.val => μ)) (R e \ S e)

/-- Copies are exactly the actual embeddings with prescribed part labels. -/
theorem partiteEmbeddingFunctions_eq_image (F : KGraph k I) (R : Network k I X) :
    KGraph.partiteEmbeddingFunctions F (partiteGraph (V := fun _ : I => X) R) =
      (copies F R).image KGraph.labelPartiteFunction := by
  ext f
  constructor
  · intro hf
    obtain ⟨_hi, hedge, hpart⟩ := KGraph.mem_partiteEmbeddingFunctions.mp hf
    let x : I → X := fun i => (f i).2
    have hfx : KGraph.labelPartiteFunction x = f := by
      funext i
      apply Sigma.ext (hpart i).symm
      exact heq_of_eq rfl
    refine Finset.mem_image.mpr ⟨x, ?_, hfx⟩
    apply (mem_copies F R x).mpr
    intro e he
    apply (toEdge_mem_partiteGraph (V := fun _ : I => X) R e _).mp
    have h := hedge e.val he
    rw [← hfx] at h
    have heq : e.val.image (KGraph.labelPartiteFunction x) =
        toEdge (fun i : e.val => x i.val) := image_globalVertexMap (V := fun _ : I => X) x e.val
    simpa only [heq] using h
  · intro hf
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hf
    apply KGraph.mem_partiteEmbeddingFunctions.mpr
    refine ⟨KGraph.labelPartiteFunction_injective x, ?_, fun _ => rfl⟩
    intro e he
    let e' : Face k I := ⟨e, F.uniform e he⟩
    have h := (toEdge_mem_partiteGraph (V := fun _ : I => X) R e' _).mpr ((mem_copies F R x).mp hx e' he)
    have heq : e.image (KGraph.labelPartiteFunction x) =
        toEdge (fun i : e => x i.val) := image_globalVertexMap (V := fun _ : I => X) x e
    simpa only [heq] using h

/-- The exact number of full assignments is the prescribed-part copy count. -/
theorem card_copies_eq (F : KGraph k I) (R : Network k I X) :
    (copies F R).card =
      (KGraph.partiteEmbeddingFunctions F (partiteGraph (V := fun _ : I => X) R)).card := by
  rw [partiteEmbeddingFunctions_eq_image]
  apply (Finset.card_image_of_injective _ ?_).symm
  intro x y h
  funext i
  exact congrArg (fun z : Σ _ : I, X => z.2) (congrFun h i)

omit [DecidableEq I] [DecidableEq X] in
/-- Local relations of a subgraph retain no extra edges. -/
theorem hostRelations_subset (R : Network k I X)
    (G : KGraph k (Σ _ : I, X)) (hG : G.edges ⊆ (partiteGraph (V := fun _ : I => X) R).edges) :
    ∀ e : Face k I, hostRelation G e.val ⊆ R e := by
  intro e x hx
  exact (toEdge_mem_partiteGraph (V := fun _ : I => X) R e x).mp (hG ((mem_hostRelation G e.val x).mp hx))

omit [DecidableEq I] [DecidableEq X] in
/-- Reconstruct a genuine subgraph exactly from its actual local relations. -/
theorem partiteGraph_hostRelations (R : Network k I X)
    (G : KGraph k (Σ _ : I, X)) (hG : G.edges ⊆ (partiteGraph (V := fun _ : I => X) R).edges) :
    (partiteGraph (V := fun _ : I => X) (fun e : Face k I => hostRelation G e.val)).edges = G.edges := by
  ext E
  constructor
  · intro hE
    obtain ⟨e, x, hx, rfl⟩ := (mem_partiteGraph (V := fun _ : I => X) _ E).mp hE
    exact (mem_hostRelation G e.val x).mp hx
  · intro hE
    obtain ⟨e, x, _hx, rfl⟩ := (mem_partiteGraph (V := fun _ : I => X) R E).mp (hG hE)
    exact (toEdge_mem_partiteGraph (V := fun _ : I => X) _ e x).mpr ((mem_hostRelation G e.val x).mpr hE)

variable {Y : Type w} [Fintype Y] [DecidableEq Y]

/-- Full pullback of every relation under one colour map. -/
def clone (R : Network k I X) (f : Y → X) : Network k I Y :=
  fun e => Finset.univ.filter fun y => (f ∘ y) ∈ R e

omit [Fintype I] [Fintype X] [DecidableEq Y] in
@[simp] theorem mem_clone (R : Network k I X) (f : Y → X)
    (e : Face k I) (y : e.val → Y) : y ∈ clone R f e ↔ f ∘ y ∈ R e := by
  simp only [clone, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Full-copy events pull back exactly, even for noninjective colour maps. -/
theorem mem_copies_clone (F : KGraph k I) (R : Network k I X) (f : Y → X)
    (x : I → Y) : x ∈ copies F (clone R f) ↔ f ∘ x ∈ copies F R := by
  simp only [mem_copies, mem_clone, Function.comp_def]

/-- Uniform clones have exactly the copy probability of the induced weights. -/
theorem copyDensity_clone_uniform (F : KGraph k I) (R : Network k I X) (f : Y → X) :
    copyDensity F (clone R f) (uniformWeight Y) =
      copyDensity F R (Palette.pushWeight f (uniformWeight Y)) := by
  rw [copyDensity, copyDensity, ← mean_indicator, ← mean_indicator]
  have h := mean_pi_push_uniform (fun _ : I => f) (indicator (copies F R))
  rw [average_eq_mean] at h
  rw [h, pi_uniformWeight]
  congr 1
  funext x
  change indicator (copies F (clone R f)) x = indicator (copies F R) (f ∘ x)
  by_cases hx : x ∈ copies F (clone R f)
  · simp only [indicator, hx, (mem_copies_clone F R f x).mp hx, ite_true]
  · have hn : f ∘ x ∉ copies F R := fun h => hx ((mem_copies_clone F R f x).mpr h)
    simp only [indicator, hx, hn, ite_false]

/-- Uniform network deletions are exactly normalized unordered graph deletions. -/
theorem editCost_uniform {n : ℕ} (R S : Network k I (Fin n)) :
    editCost R S (uniformWeight (Fin n)) =
      (((partiteGraph (V := fun _ : I => Fin n) R).edges \ (partiteGraph (V := fun _ : I => Fin n) S).edges).card : ℝ) / (n : ℝ)^k := by
  have hd : (partiteGraph (V := fun _ : I => Fin n) R).edges \
      (partiteGraph (V := fun _ : I => Fin n) S).edges =
      (partiteGraph (V := fun _ : I => Fin n) (fun e => R e \ S e)).edges := by
    have h := Regularity.partiteGraph_sdiff_edges (V := fun _ : I => Fin n) R S
    apply Finset.ext
    intro E
    have he := congrArg (fun T => E ∈ T) h
    simpa only [Finset.mem_sdiff, mem_partiteGraph] using Iff.of_eq he
  rw [editCost, hd, VertexRefinement.card_partiteGraph_eq_sum, Nat.cast_sum, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro e _
  rw [pi_uniformWeight, mass_uniform]
  simp only [Fintype.card_fun, Fintype.card_fin, Fintype.card_coe, e.property, Nat.cast_pow]

end SingletonTransfer.WeightedPartite
