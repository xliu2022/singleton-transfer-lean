module

public import SingletonTransfer.Reduced.Basic
public import SingletonTransfer.Reduced.SamplingBasic

/-!
# Labelled sampling and projection of reduced embeddings

A sample is a list, so the same original vertex can receive several labels.
The sampled constituent contains precisely those labelled tuples whose image
is an original edge. Any reduced embedding into the sampled system projects
back to the original system. Repetitions do not identify original graph
vertices: their index map is unchanged and remains injective.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

universe u v w

open scoped BigOperators

variable {k s : ℕ} {I : Type u} {V : Type v} {ι : Type w} [LinearOrder I]

attribute [local instance] Classical.propDecidable

/-- The image of a labelled tuple under one sample list in each face class. -/
def sampleTuple (R : ReducedGraph k I)
    (σ : ∀ X, Fin s → Fin (R.size X)) (e : Face k I)
    (a : Fin k → Fin s) : R.Tuple e :=
  fun i => σ (KGraph.faceTuple e.val e.property i) (a i)

/-- Allowed tuples of sample positions, counted with their multiplicities. -/
def sampledConstituents (R : ReducedGraph k I)
    (σ : ∀ X, Fin s → Fin (R.size X)) : Face k I → Palette k (Fin s) :=
  fun e => ⟨Finset.univ.filter fun a => R.sampleTuple σ e a ∈ R.tuples e⟩

@[simp] theorem mem_sampledConstituents (R : ReducedGraph k I)
    (σ : ∀ X, Fin s → Fin (R.size X)) (e : Face k I) (a : Fin k → Fin s) :
    a ∈ (R.sampledConstituents σ e).tuples ↔
      R.sampleTuple σ e a ∈ R.tuples e := by
  simp only [sampledConstituents, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Project a reduced embedding through the lists defining a sampled system. -/
def Embedding.projectSamples {F : KGraph k V} {R : ReducedGraph k I}
    (σ : ∀ X, Fin s → Fin (R.size X)) (hs : 0 < s)
    (f : Embedding F (ofConstituents (R.sampledConstituents σ) hs)) :
    Embedding F R where
  vertexMap := f.vertexMap
  faceColours := fun X => σ X (f.faceColours X)
  map_edge := by
    intro e he
    exact (mem_sampledConstituents R σ _ _).mp (f.map_edge e he)

@[simp] theorem Embedding.projectSamples_vertexMap {F : KGraph k V}
    {R : ReducedGraph k I} (σ : ∀ X, Fin s → Fin (R.size X)) (hs : 0 < s)
    (f : Embedding F (ofConstituents (R.sampledConstituents σ) hs)) :
    (f.projectSamples σ hs).vertexMap = f.vertexMap := rfl

/-- Sampling cannot create a forbidden reduced embedding. -/
theorem FreeFamily.sampled {C : ι → Type v} {F : ∀ i, KGraph k (C i)}
    {R : ReducedGraph k I} (hR : FreeFamily F R)
    (σ : ∀ X, Fin s → Fin (R.size X)) (hs : 0 < s) :
    FreeFamily F (ofConstituents (R.sampledConstituents σ) hs) := by
  rintro i ⟨f⟩
  exact hR i ⟨f.projectSamples σ hs⟩

/-- The density of a sampled constituent is an exact finite average over
its labelled positions. -/
theorem sampled_uniformValue_eq_average (R : ReducedGraph k I)
    (σ : ∀ X, Fin s → Fin (R.size X)) (e : Face k I) :
    ReducedConstituents.uniformValue (R.sampledConstituents σ e) =
      Reduced.Sampling.average (fun a : Fin k → Fin s =>
        if R.sampleTuple σ e a ∈ R.tuples e then (1 : ℝ) else 0) := by
  simp [ReducedConstituents.uniformValue, sampledConstituents,
    Reduced.Sampling.average]

end SingletonTransfer.ReducedGraph
