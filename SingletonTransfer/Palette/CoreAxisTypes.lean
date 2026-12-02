module

public import SingletonTransfer.Palette.CoreFacePalette
public import SingletonTransfer.Hypergraph.Blowup
public import SingletonTransfer.Hypergraph.ProductCoordinates
public import SingletonTransfer.Weighted.RootPartitionFibers

/-! # Product types retaining at least one auxiliary coordinate

The type set contains the auxiliary product and every single-core axis.
Every type retains an auxiliary coordinate, which later makes the finite
compiler inject into the categorical product even when core projections repeat.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y

variable {I : Type u} [Fintype I] [DecidableEq I]
  {B : I → Type v} {A : I → Type w}

abbrev TypeSpace (B : I → Type v) (A : I → Type w) :=
  {x : ∀ i, B i ⊕ A i // ∃ i a, x i = Sum.inr a}

variable [Nonempty I]

def auxPoint (x : ∀ i, A i) : TypeSpace B A :=
  ⟨fun i => Sum.inr (x i), by
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨i, x i, rfl⟩⟩

omit [Fintype I] [DecidableEq I] in
@[simp] theorem auxPoint_val (x : ∀ i, A i) (i : I) :
    (auxPoint (B := B) x).val i = Sum.inr (x i) := rfl

omit [Fintype I] [DecidableEq I] in
theorem auxPoint_injective : Function.Injective (auxPoint (B := B) (A := A)) := by
  intro x y h
  funext i
  exact Sum.inr_injective (congrArg (fun z => z.val i) h)

variable [Nontrivial I]

def point (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val) : TypeSpace B A :=
  ⟨(Equiv.piSplitAt j (fun i => B i ⊕ A i)).symm (Sum.inl b, fun i => Sum.inr (x i)), by
    obtain ⟨i, hij⟩ := exists_ne j
    refine ⟨i, x ⟨i, hij⟩, ?_⟩
    simp only [Equiv.piSplitAt_symm_apply, hij, dite_false]⟩

omit [Fintype I] [Nonempty I] in
@[simp] theorem point_self (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    (point j b x).val j = Sum.inl b := by
  simp only [point, Equiv.piSplitAt_symm_apply, dite_true]

omit [Fintype I] [Nonempty I] in
theorem point_other (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val)
    (i : I) (hij : i ≠ j) : (point j b x).val i = Sum.inr (x ⟨i, hij⟩) := by
  simp only [point, Equiv.piSplitAt_symm_apply, hij, dite_false]

omit [Fintype I] [Nonempty I] in
theorem point_core_injective (j : I) (x : B j → ∀ i : {i : I // i ≠ j}, A i.val) :
    Function.Injective (fun b => point j b (x b)) := by
  intro b c h
  have he := congrArg (fun z : TypeSpace B A => z.val j) h
  simpa only [point_self, Sum.inl.injEq] using he

variable [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}

attribute [local instance] Classical.propDecidable

abbrev Profiles (C : ∀ i, ProperFace (s + 1) (A i) → Type z) :=
  ∀ i, FacePalette.Profile (C i)

def profileGraph (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C) :
    KGraph (s + 1) (TypeSpace B A) :=
  (KGraph.pi (fun i => (P i).profileGraph (p i))).clone Subtype.val

def embeddingOfProjections {V : Type y} [DecidableEq V] (H : KGraph (s + 1) V)
    (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C)
    (t : V → TypeSpace B A) (ht : Function.Injective t)
    (f : ∀ i, KGraph.Hom H ((P i).profileGraph (p i)))
    (hf : ∀ v i, (t v).val i = f i v) : KGraph.Embedding H (profileGraph P p) where
  toFun := t
  injective := ht
  map_edge := by
    intro E hE
    apply KGraph.mem_clone.mpr
    refine ⟨?_, ?_⟩
    · rw [card_image_of_injective _ ht]
      exact H.uniform E hE
    · rw [image_image]
      have he : (fun v => (t v).val) = KGraph.Hom.pi f := by
        funext v i
        exact hf v i
      change E.image (fun v => (t v).val) ∈ _
      rw [he]
      exact (KGraph.Hom.pi f).map_edge E hE

def auxEmbedding (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (p : Profiles C) :
    KGraph.Embedding (KGraph.pi (fun i => (P i).aux.graphOfProfile (p i))) (profileGraph P p) :=
  embeddingOfProjections _ P p auxPoint auxPoint_injective
    (fun i => ((P i).auxEmbedding (p i)).toHom.comp
      (KGraph.coordinateHom (fun i => (P i).aux.graphOfProfile (p i)) i)) (fun _ _ => rfl)

variable {κ : Type*} {V : κ → Type*} {R : Type*}

/-- Every single shared profile induces a genuine join partition with the
same type coloring. This only refers to actual finite graphs and embeddings. -/
structure Admissible (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (V a)) (χ : TypeSpace B A → Option R) : Prop where
  independent : ∀ p : Profiles C, ∀ l (E : Finset (TypeSpace B A)),
    E ∈ (profileGraph P p).edges → ¬ ∀ x ∈ E, χ x = some l
  data_free : ∀ p : Profiles C, ∀ a (f : KGraph.Embedding (F a) (profileGraph P p)),
    ∃ v, χ (f v) ≠ none

def Admissible.partition {P : ∀ i, CoreFacePalette s (B i) (A i) (C i)}
    {F : ∀ a, KGraph (s + 1) (V a)} {χ : TypeSpace B A → Option R}
    (h : Admissible P F χ) (p : Profiles C) : KGraph.JoinPartition F (profileGraph P p) R where
  color := χ
  independent := h.independent p
  data_free := h.data_free p

end SingletonTransfer.CoreAxis
