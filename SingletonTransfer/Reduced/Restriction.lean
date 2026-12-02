module

public import SingletonTransfer.Reduced.Basic

/-!
# Restriction to an increasing subset of reduced indices

Restriction retains the face classes and constituents indexed by the chosen
indices. A reduced embedding into a restriction extends to the original
system, including all source vertices and all choices on the embedded faces.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

universe u v w z

variable {k s : ℕ} {I : Type u} {J : Type v} {V : Type w} {ι : Type z}
  [LinearOrder I] [LinearOrder J]

/-- A common-label restriction projects back by extending its face colors
to all target faces. The forbidden graph itself needs no chosen vertex order. -/
def Embedding.projectConstituentRestriction {F : KGraph k V}
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s) (f : J ↪o I)
    (g : Embedding F (ofConstituents (fun e => B (Face.map f.toEmbedding e)) hs)) :
    Embedding F (ofConstituents B hs) := by
  let χ₀ : Face (k - 1) J → Fin s := g.faceColours
  let χ : Face (k - 1) I → Fin s :=
    Function.extend (Face.map f.toEmbedding) χ₀ (fun _ => ⟨0, hs⟩)
  refine {
    vertexMap := g.vertexMap.trans f.toEmbedding
    faceColours := χ
    map_edge := ?_ }
  intro e he
  let E : Face k J := Face.map g.vertexMap ⟨e, F.uniform e he⟩
  have h := g.map_edge e he
  change (χ₀ ∘ KGraph.faceTuple E.val E.property) ∈
    (B (Face.map f.toEmbedding E)).tuples at h
  have hχ : χ ∘ KGraph.faceTuple (Face.map f.toEmbedding E).val
      (Face.map f.toEmbedding E).property =
      χ₀ ∘ KGraph.faceTuple E.val E.property := by
    have hfaces : KGraph.faceTuple (Face.map f.toEmbedding E).val
        (Face.map f.toEmbedding E).property =
        Face.map f.toEmbedding ∘ KGraph.faceTuple E.val E.property :=
      (KGraph.faceTuple_map E.val E.property f).symm
    rw [hfaces]
    funext i
    exact (Face.map f.toEmbedding).injective.extend_apply χ₀
      (fun _ => ⟨0, hs⟩) (KGraph.faceTuple E.val E.property i)
  rw [← hχ] at h
  change (ofConstituents B hs).sectionTuple χ (Face.map f.toEmbedding E) ∈
    (ofConstituents B hs).tuples (Face.map f.toEmbedding E) at h
  exact Eq.mp (congrArg (fun E => (ofConstituents B hs).sectionTuple χ E ∈
    (ofConstituents B hs).tuples E)
    (Face.map_comp g.vertexMap f.toEmbedding ⟨e, F.uniform e he⟩)) h

/-- A common-label restriction cannot introduce a forbidden reduced copy. -/
theorem FreeFamily.restrictConstituents {C : ι → Type w}
    {F : ∀ i, KGraph k (C i)}
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s)
    (hB : FreeFamily F (ofConstituents B hs)) (f : J ↪o I) :
    FreeFamily F (ofConstituents (fun e => B (Face.map f.toEmbedding e)) hs) := by
  rintro i ⟨g⟩
  exact hB i ⟨g.projectConstituentRestriction B hs f⟩

/-- Constituent density is unchanged on a common-label restriction. -/
theorem uniformDense_restrictConstituents
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s) {d : ℝ}
    (hB : (ofConstituents B hs).UniformDense d) (f : J ↪o I) :
    (ofConstituents (fun e => B (Face.map f.toEmbedding e)) hs).UniformDense d := by
  apply (ofConstituents_uniformDense_iff _ hs d).mpr
  exact ((ofConstituents_uniformDense_iff B hs d).mp hB).restrict f.toEmbedding

/-- Coordinatewise transport identifies the tuple type of a restricted
constituent with that of its original constituent. -/
def restrictTupleEquiv (R : ReducedGraph k I) (f : J ↪o I) (e : Face k J) :
    (∀ i : Fin k, Fin (R.size (Face.map f.toEmbedding
      (KGraph.faceTuple e.val e.property i)))) ≃ R.Tuple (Face.map f.toEmbedding e) :=
  Equiv.piCongrRight fun i =>
    (Fin.castOrderIso (congrArg R.size
      (congrFun (KGraph.faceTuple_map e.val e.property f) i))).toEquiv

/-- Restrict an arbitrary system of nonempty classes to increasing indices. -/
def restrict (R : ReducedGraph k I) (f : J ↪o I) : ReducedGraph k J where
  size := fun X => R.size (Face.map f.toEmbedding X)
  size_pos := fun X => R.size_pos (Face.map f.toEmbedding X)
  tuples := fun e => (R.tuples (Face.map f.toEmbedding e)).map
    (R.restrictTupleEquiv f e).symm.toEmbedding

@[simp] theorem restrict_size (R : ReducedGraph k I) (f : J ↪o I)
    (X : Face (k - 1) J) :
    (R.restrict f).size X = R.size (Face.map f.toEmbedding X) := rfl

@[simp] theorem restrict_tuples_card (R : ReducedGraph k I) (f : J ↪o I)
    (e : Face k J) :
    ((R.restrict f).tuples e).card = (R.tuples (Face.map f.toEmbedding e)).card :=
  Finset.card_map _

theorem mem_restrict (R : ReducedGraph k I) (f : J ↪o I) (e : Face k J)
    (a : (R.restrict f).Tuple e) :
    a ∈ (R.restrict f).tuples e ↔
      R.restrictTupleEquiv f e a ∈ R.tuples (Face.map f.toEmbedding e) := by
  change a ∈ (R.tuples (Face.map f.toEmbedding e)).map
    (R.restrictTupleEquiv f e).symm.toEmbedding ↔ _
  constructor
  · intro h
    obtain ⟨b, hb, rfl⟩ := Finset.mem_map.mp h
    change (R.restrictTupleEquiv f e) ((R.restrictTupleEquiv f e).symm b) ∈ _
    rw [Equiv.apply_symm_apply]
    exact hb
  · intro h
    exact Finset.mem_map.mpr ⟨R.restrictTupleEquiv f e a, h,
      (R.restrictTupleEquiv f e).symm_apply_apply a⟩

/-- Every constituent and its full product of classes retain the same size. -/
theorem UniformDense.restrict {R : ReducedGraph k I} {d : ℝ}
    (hR : R.UniformDense d) (f : J ↪o I) : (R.restrict f).UniformDense d := by
  intro e
  have hprod : (∏ i : Fin k, ((R.restrict f).size
      (KGraph.faceTuple e.val e.property i) : ℝ)) =
      ∏ i : Fin k, (R.size (KGraph.faceTuple (Face.map f.toEmbedding e).val
        (Face.map f.toEmbedding e).property i) : ℝ) := by
    apply Finset.prod_congr rfl
    intro i _
    exact congrArg (fun X => (R.size X : ℝ))
      (congrFun (KGraph.faceTuple_map e.val e.property f) i)
  rw [hprod, restrict_tuples_card]
  exact hR (Face.map f.toEmbedding e)

/-- Extend a dependent section by extending its natural-number labels;
the range condition follows from injectivity of the face map. -/
def extendSection (R : ReducedGraph k I) (f : J ↪o I)
    (χ : ∀ X, Fin ((R.restrict f).size X)) : ∀ X, Fin (R.size X) := by
  intro X
  refine ⟨Function.extend (Face.map f.toEmbedding) (fun Y => (χ Y).val)
    (fun _ => 0) X, ?_⟩
  classical
  by_cases hX : ∃ Y, Face.map f.toEmbedding Y = X
  · obtain ⟨Y, rfl⟩ := hX
    rw [(Face.map f.toEmbedding).injective.extend_apply]
    exact (χ Y).isLt
  · rw [Function.extend_apply' _ _ _ hX]
    exact R.size_pos X

@[simp] theorem extendSection_map (R : ReducedGraph k I) (f : J ↪o I)
    (χ : ∀ X, Fin ((R.restrict f).size X)) (X : Face (k - 1) J) :
    R.extendSection f χ (Face.map f.toEmbedding X) = χ X := by
  apply Fin.ext
  exact (Face.map f.toEmbedding).injective.extend_apply
    (fun Y => (χ Y).val) (fun _ => 0) X

theorem restrictTupleEquiv_sectionTuple (R : ReducedGraph k I) (f : J ↪o I)
    (χ : ∀ X, Fin ((R.restrict f).size X)) (e : Face k J) :
    R.restrictTupleEquiv f e ((R.restrict f).sectionTuple χ e) =
      R.sectionTuple (R.extendSection f χ) (Face.map f.toEmbedding e) := by
  funext i
  apply Fin.ext
  change (χ (KGraph.faceTuple e.val e.property i)).val =
    (R.extendSection f χ (KGraph.faceTuple (Face.map f.toEmbedding e).val
      (Face.map f.toEmbedding e).property i)).val
  have hface : KGraph.faceTuple (Face.map f.toEmbedding e).val
      (Face.map f.toEmbedding e).property i =
      Face.map f.toEmbedding (KGraph.faceTuple e.val e.property i) :=
    (congrFun (KGraph.faceTuple_map e.val e.property f) i).symm
  rw [hface]
  rw [extendSection_map]

/-- Extend a reduced embedding from the restricted indices to the original
system. Its injective source vertex map is composed with the index embedding. -/
def Embedding.projectRestriction {F : KGraph k V} {R : ReducedGraph k I}
    (f : J ↪o I) (g : Embedding F (R.restrict f)) : Embedding F R where
  vertexMap := g.vertexMap.trans f.toEmbedding
  faceColours := R.extendSection f g.faceColours
  map_edge := by
    intro e he
    have h := (mem_restrict R f _ _).mp (g.map_edge e he)
    rw [restrictTupleEquiv_sectionTuple] at h
    exact Eq.mp (congrArg (fun E => R.sectionTuple (R.extendSection f g.faceColours) E ∈
      R.tuples E) (Face.map_comp g.vertexMap f.toEmbedding ⟨e, F.uniform e he⟩)) h

/-- Restriction cannot create a forbidden reduced embedding. -/
theorem FreeFamily.restrict {C : ι → Type w} {F : ∀ i, KGraph k (C i)}
    {R : ReducedGraph k I} (hR : FreeFamily F R) (f : J ↪o I) :
    FreeFamily F (R.restrict f) := by
  rintro i ⟨g⟩
  exact hR i ⟨g.projectRestriction f⟩

end SingletonTransfer.ReducedGraph
