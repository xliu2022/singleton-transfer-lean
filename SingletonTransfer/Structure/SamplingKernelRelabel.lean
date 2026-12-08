module

public import SingletonTransfer.Structure.SamplingHomPositivity
public import SingletonTransfer.Hypergraph.Relabel

/-! # Kernel homomorphism positivity with arbitrary finite vertex types -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory KGraph

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

theorem homDensity_relabel (W : Hypergraphon k Ω) (A : KGraph k U) (e : U ≃ V)
    (μ : Measure Ω) [IsProbabilityMeasure μ] : W.homDensity μ (A.relabel e) = W.homDensity μ A :=
  le_antisymm (W.homDensity_mono_embedding μ (A.relabelEmbedding e))
    (W.homDensity_mono_embedding μ (A.relabelInverseEmbedding e))

/-- Positivity transfer has no restriction to a particular finite labelling. -/
theorem homDensity_pos_of_graphHom (W : Hypergraphon k Ω) {A : KGraph k U} {B : KGraph k V}
    (f : KGraph.Hom A B) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hB : 0 < W.homDensity μ B) : 0 < W.homDensity μ A := by
  let eA := Fintype.equivFin U
  let eB := Fintype.equivFin V
  let A' : FiniteGraph k := ⟨Fintype.card U, A.relabel eA⟩
  let B' : FiniteGraph k := ⟨Fintype.card V, B.relabel eB⟩
  let g : KGraph.Hom A'.2 B'.2 :=
    (B.relabelEmbedding eB).toHom.comp (f.comp (A.relabelInverseEmbedding eA).toHom)
  have hB' : 0 < W.homDensity μ B'.2 := by
    change 0 < W.homDensity μ (B.relabel eB)
    rwa [homDensity_relabel]
  have hA' := W.homDensity_pos_of_hom A' B' g μ hB'
  change 0 < W.homDensity μ (A.relabel eA) at hA'
  rwa [homDensity_relabel] at hA'

theorem homDensity_zero_of_graphHom (W : Hypergraphon k Ω) {A : KGraph k U} {B : KGraph k V}
    (f : KGraph.Hom A B) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hA : W.homDensity μ A = 0) : W.homDensity μ B = 0 := by
  apply le_antisymm _ (W.homDensity_nonneg μ B)
  by_contra h
  have hp := W.homDensity_pos_of_graphHom f μ (lt_of_not_ge h)
  simp only [hA, lt_self_iff_false] at hp

end SingletonTransfer.Structure.Hypergraphon
