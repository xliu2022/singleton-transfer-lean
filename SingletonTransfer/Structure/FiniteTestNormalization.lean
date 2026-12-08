module

public import SingletonTransfer.Structure.FiniteGraphKernel
public import SingletonTransfer.Hypergraph.SourceCopyTransport

/-! # Canonical finite source labels preserve densities and freeness -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph MeasureTheory

universe u v w
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def finiteTestOf (G : KGraph k V) : FiniteGraph k :=
  ⟨Fintype.card V, G.relabel (Fintype.equivFin V)⟩

theorem homDensity_finiteTestOf {Ω : Type v} [MeasurableSpace Ω]
    (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] (G : KGraph k V) :
    W.homDensity μ (finiteTestOf G).2 = W.homDensity μ G :=
  W.homDensity_relabel G (Fintype.equivFin V) μ

omit [Fintype V] [DecidableEq V] in
theorem density_source_relabel {ι : Type u} {C : ι → Type v} {D : ι → Type w}
    [∀ i, DecidableEq (C i)] [∀ i, DecidableEq (D i)]
    (F : ∀ i, KGraph k (C i)) (e : ∀ i, C i ≃ D i) :
    OrdinaryDensity.density (fun i => (F i).relabel (e i)) = OrdinaryDensity.density F := by
  unfold OrdinaryDensity.density
  congr 1
  ext d
  simp only [Set.mem_ofPred_eq, OrdinaryDensity.admissible, OrdinaryDensity.realizable,
    FreeFamily, free_relabel_source]

omit [Fintype V] [DecidableEq V] in
theorem density_finiteTestOf {ι : Type u} {C : ι → Type v}
    [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i)) :
    OrdinaryDensity.density (fun i => (finiteTestOf (F i)).2) = OrdinaryDensity.density F :=
  density_source_relabel F (fun i => Fintype.equivFin (C i))

end SingletonTransfer.Structure
