module

public import SingletonTransfer.Theorems.DenseCopies
public import SingletonTransfer.Regularity.PartiteBasic
public import SingletonTransfer.Regularity.TypeMapCollisions

/-!
# Actual copies respecting prescribed vertex parts

Every target vertex is assigned to its own part, so a part-preserving
vertex function is automatically injective. The crossing partite clone
of an ordinary host records all edge-preserving functions into that host;
only globally colliding functions distinguish its copies from embeddings.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open Regularity

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {J : Type u} [Fintype J] [DecidableEq J]
  {V : J → Type v} [∀ j, Fintype (V j)] [DecidableEq (Sigma V)]

/-- Actual injective edge-preserving functions, with each target vertex
in its prescribed part of the host. -/
def partiteEmbeddingFunctions (F : KGraph k J) (G : KGraph k (Sigma V)) :
    Finset (J → Sigma V) :=
  (embeddingFunctions F G).filter fun f => ∀ j, (f j).fst = j

@[simp] theorem mem_partiteEmbeddingFunctions {F : KGraph k J}
    {G : KGraph k (Sigma V)} {f : J → Sigma V} :
    f ∈ partiteEmbeddingFunctions F G ↔
      Function.Injective f ∧ (∀ e ∈ F.edges, e.image f ∈ G.edges) ∧
        ∀ j, (f j).fst = j := by
  simp only [partiteEmbeddingFunctions, Finset.mem_filter, mem_embeddingFunctions, and_assoc]

omit [Fintype J] [DecidableEq J] [∀ j, Fintype (V j)] [DecidableEq (Sigma V)] in
/-- Distinct prescribed parts force distinct actual vertices. -/
theorem injective_of_prescribed_parts {f : J → Sigma V}
    (hf : ∀ j, (f j).fst = j) : Function.Injective f := by
  intro i j hij
  simpa only [hf] using congrArg Sigma.fst hij

variable {W : Type v} [Fintype W] [DecidableEq W]

/-- The crossing clone with one original-host copy in each target part. -/
def partiteClone (G : KGraph k W) (J : Type u) [Fintype J] [DecidableEq J] :
    KGraph k (Σ _ : J, W) where
  edges := (G.clone (fun x : Σ _ : J, W => x.2)).edges.filter Crossing
  uniform := fun e he => (G.clone (fun x : Σ _ : J, W => x.2)).uniform e
    (Finset.mem_filter.mp he).1

@[simp] theorem mem_partiteClone {G : KGraph k W} {e : Finset (Σ _ : J, W)} :
    e ∈ (G.partiteClone J).edges ↔
      e.card = k ∧ e.image (fun x : Σ _ : J, W => x.2) ∈ G.edges ∧ Crossing e := by
  simp only [partiteClone, Finset.mem_filter, mem_clone, and_assoc]

theorem partiteClone_crossing (G : KGraph k W) (e : Finset (Σ _ : J, W))
    (he : e ∈ (G.partiteClone J).edges) : Crossing e :=
  (mem_partiteClone.mp he).2.2

/-- Label each chosen original vertex by the target vertex that chose it. -/
def labelPartiteFunction (f : J → W) : J → (Σ _ : J, W) := fun j => ⟨j, f j⟩

omit [Fintype J] [DecidableEq J] [Fintype W] [DecidableEq W] in
theorem labelPartiteFunction_injective (f : J → W) :
    Function.Injective (labelPartiteFunction f) :=
  injective_of_prescribed_parts (fun _ => rfl)

omit [Fintype J] [Fintype W] in
theorem crossing_image_labelPartiteFunction (e : Finset J) (f : J → W) :
    Crossing (e.image (labelPartiteFunction f)) := by
  rintro x hx y hy hxy
  obtain ⟨i, _hi, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨j, _hj, rfl⟩ := Finset.mem_image.mp hy
  exact congrArg (labelPartiteFunction f) hxy

/-- A labelled function is a partite copy exactly when its original
function preserves the target's edges. Global collisions are allowed. -/
theorem labelPartiteFunction_mem_iff (F : KGraph k J) (G : KGraph k W) (f : J → W) :
    labelPartiteFunction f ∈ partiteEmbeddingFunctions F (G.partiteClone J) ↔
      ∀ e ∈ F.edges, e.image f ∈ G.edges := by
  rw [mem_partiteEmbeddingFunctions]
  constructor
  · intro h e he
    have h' := (mem_partiteClone.mp (h.2.1 e he)).2.1
    simpa only [Finset.image_image, labelPartiteFunction, Function.comp_def] using h'
  · intro h
    refine ⟨labelPartiteFunction_injective f, ?_, fun _ => rfl⟩
    intro e he
    apply mem_partiteClone.mpr
    refine ⟨?_, ?_, crossing_image_labelPartiteFunction e f⟩
    · exact (Finset.card_image_of_injective e (labelPartiteFunction_injective f)).trans (F.uniform e he)
    · simpa only [Finset.image_image, labelPartiteFunction, Function.comp_def] using h e he

/-- Removing the prescribed part labels recovers the original function. -/
theorem project_partiteFunction_injective_on (F : KGraph k J) (G : KGraph k W) :
    Set.InjOn (fun f : J → (Σ _ : J, W) => fun j => (f j).2)
      (partiteEmbeddingFunctions F (G.partiteClone J) : Set (J → (Σ _ : J, W))) := by
  intro f hf g hg heq
  funext j
  have hfpart := (mem_partiteEmbeddingFunctions.mp hf).2.2 j
  have hgpart := (mem_partiteEmbeddingFunctions.mp hg).2.2 j
  have hval := congrFun heq j
  apply Sigma.ext (hfpart.trans hgpart.symm)
  exact heq_of_eq hval

/-- Every projected partite copy is either an actual original embedding
or one of the explicitly counted globally colliding functions. -/
theorem card_partiteEmbeddingFunctions_clone_le (F : KGraph k J) (G : KGraph k W) :
    (partiteEmbeddingFunctions F (G.partiteClone J)).card ≤
      (embeddingFunctions F G).card +
        (Finset.univ.filter (fun f : J → W => ¬ Function.Injective f)).card := by
  let project : (J → (Σ _ : J, W)) → (J → W) := fun f j => (f j).2
  have hmap : (partiteEmbeddingFunctions F (G.partiteClone J)).image project ⊆
      embeddingFunctions F G ∪ Finset.univ.filter (fun f : J → W => ¬ Function.Injective f) := by
    intro f hf
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.mp hf
    by_cases hinj : Function.Injective (project g)
    · apply Finset.mem_union_left
      apply mem_embeddingFunctions.mpr
      refine ⟨hinj, ?_⟩
      intro e he
      have h := (mem_partiteClone.mp ((mem_partiteEmbeddingFunctions.mp hg).2.1 e he)).2.1
      simpa only [project, Finset.image_image, Function.comp_def] using h
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hinj⟩)
  calc
    _ = ((partiteEmbeddingFunctions F (G.partiteClone J)).image project).card :=
      (Finset.card_image_of_injOn (project_partiteFunction_injective_on F G)).symm
    _ ≤ (embeddingFunctions F G ∪
        Finset.univ.filter (fun f : J → W => ¬ Function.Injective f)).card := Finset.card_le_card hmap
    _ ≤ _ := Finset.card_union_le _ _

/-- The exact collision loss is at most choose(v(F),2)/n after normalization. -/
theorem card_partiteEmbeddingFunctions_clone_div_le (F : KGraph k J)
    {n : ℕ} (hn : 0 < n) (G : KGraph k (Fin n)) :
    ((partiteEmbeddingFunctions F (G.partiteClone J)).card : ℝ) /
        (n : ℝ) ^ Fintype.card J ≤
      ((embeddingFunctions F G).card : ℝ) / (n : ℝ) ^ Fintype.card J +
        ((Fintype.card J).choose 2 : ℝ) / n := by
  have hcount : ((partiteEmbeddingFunctions F (G.partiteClone J)).card : ℝ) ≤
      (embeddingFunctions F G).card +
        (Finset.univ.filter (fun f : J → Fin n => ¬ Function.Injective f)).card := by
    exact_mod_cast card_partiteEmbeddingFunctions_clone_le F G
  calc
    _ ≤ ((embeddingFunctions F G).card +
        (Finset.univ.filter (fun f : J → Fin n => ¬ Function.Injective f)).card : ℝ) /
          (n : ℝ) ^ Fintype.card J :=
      div_le_div_of_nonneg_right hcount (pow_nonneg (Nat.cast_nonneg n) _)
    _ ≤ _ := by
      rw [add_div]
      exact add_le_add le_rfl (PartiteComplex.card_noninjective_uniform_div_le (J := J) (n := n) hn)

end SingletonTransfer.KGraph
