module

public import SingletonTransfer.Hypergraph.Faces
public import SingletonTransfer.Reduced.Homogeneous

/-!
# Finite reduced hypergraphs

Each `(k-1)`-set of indices has its own nonempty finite vertex class. A
constituent on a `k`-set records the allowed tuples, in vertex-deletion order.
The labels of a class are `Fin (size X)`; different classes remain distinct.

A reduced embedding has an injective map of the original vertices and chooses
one label in every target face class. Only choices on the embedded graph are
constrained. Extending the other choices is harmless because classes are
nonempty. In particular, isolated vertices of the original graph are retained.
-/

@[expose] public section

namespace SingletonTransfer

universe u v w

open scoped BigOperators

structure ReducedGraph (k : ℕ) (I : Type u) [LinearOrder I] where
  size : Face (k - 1) I → ℕ
  size_pos : ∀ X, 0 < size X
  tuples : ∀ e : Face k I,
    Finset (∀ i : Fin k, Fin (size (KGraph.faceTuple e.val e.property i)))

namespace ReducedGraph

variable {k s : ℕ} {I : Type u} {V : Type v} {ι : Type w}
  [LinearOrder I]

/-- A tuple chooses one label in each of a constituent's face classes. -/
abbrev Tuple (R : ReducedGraph k I) (e : Face k I) :=
  ∀ i : Fin k, Fin (R.size (KGraph.faceTuple e.val e.property i))

/-- Restrict a global face assignment to the faces of one constituent. -/
def sectionTuple (R : ReducedGraph k I)
    (χ : ∀ X, Fin (R.size X)) (e : Face k I) : R.Tuple e :=
  fun i => χ (KGraph.faceTuple e.val e.property i)

/-- Every constituent has at least the specified density. -/
def UniformDense (R : ReducedGraph k I) (d : ℝ) : Prop :=
  ∀ e, d * (∏ i : Fin k, (R.size (KGraph.faceTuple e.val e.property i) : ℝ)) ≤
    ((R.tuples e).card : ℝ)

/-- An injective index map and a consistent choice of vertices in its face
classes that send all original edges to constituent edges. -/
structure Embedding (F : KGraph k V) (R : ReducedGraph k I) where
  vertexMap : V ↪ I
  faceColours : ∀ X, Fin (R.size X)
  map_edge : ∀ e (he : e ∈ F.edges),
    R.sectionTuple faceColours (Face.map vertexMap ⟨e, F.uniform e he⟩) ∈
      R.tuples (Face.map vertexMap ⟨e, F.uniform e he⟩)

/-- Exclude reduced embeddings of every graph in the forbidden family. -/
def FreeFamily {C : ι → Type v} (F : ∀ i, KGraph k (C i))
    (R : ReducedGraph k I) : Prop := ∀ i, ¬ Nonempty (Embedding (F i) R)

/-- A system with one common label set but possibly different constituents. -/
def ofConstituents (B : Face k I → Palette k (Fin s)) (hs : 0 < s) :
    ReducedGraph k I where
  size := fun _ => s
  size_pos := fun _ => hs
  tuples := fun e => (B e).tuples

/-- The same palette placed at every constituent. -/
def ofPalette (P : Palette k (Fin s)) (hs : 0 < s) : ReducedGraph k I :=
  ofConstituents (fun _ => P) hs

@[simp] theorem ofConstituents_size
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s) (X : Face (k - 1) I) :
    (ofConstituents B hs).size X = s := rfl

@[simp] theorem ofConstituents_tuples
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s) (e : Face k I) :
    (ofConstituents B hs).tuples e = (B e).tuples := rfl

theorem ofConstituents_uniformDense_iff
    (B : Face k I → Palette k (Fin s)) (hs : 0 < s) (d : ℝ) :
    (ofConstituents B hs).UniformDense d ↔ ReducedConstituents.UniformDense B d := by
  simp [UniformDense, ReducedConstituents.UniformDense, ofConstituents]

/-- Every class assignment is a choice in a nonempty finite product. -/
def defaultSection (R : ReducedGraph k I) : ∀ X, Fin (R.size X) :=
  fun X => ⟨0, R.size_pos X⟩

/-- A tuple is one point of the full product of its constituent's classes. -/
theorem tuple_card (R : ReducedGraph k I) (e : Face k I) :
    Fintype.card (R.Tuple e) = ∏ i : Fin k, R.size (KGraph.faceTuple e.val e.property i) := by
  simp only [Tuple, Fintype.card_pi, Fintype.card_fin]

/-- On any existing constituent, the density parameter is at most one. -/
theorem UniformDense.le_one {R : ReducedGraph k I} {d : ℝ}
    (hR : R.UniformDense d) (e : Face k I) : d ≤ 1 := by
  have hp : (0 : ℝ) < ∏ i : Fin k, (R.size (KGraph.faceTuple e.val e.property i) : ℝ) :=
    Finset.prod_pos fun i _ => Nat.cast_pos.mpr (R.size_pos _)
  have hc : ((R.tuples e).card : ℝ) ≤
      ∏ i : Fin k, (R.size (KGraph.faceTuple e.val e.property i) : ℝ) := by
    have hc := Finset.card_le_univ (R.tuples e)
    rw [tuple_card] at hc
    exact_mod_cast hc
  exact (mul_le_mul_iff_left₀ hp).mp (by simpa only [one_mul] using (hR e).trans hc)

end ReducedGraph

end SingletonTransfer
