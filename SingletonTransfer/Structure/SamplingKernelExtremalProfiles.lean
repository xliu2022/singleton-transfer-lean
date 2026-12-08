module

public import SingletonTransfer.Structure.SamplingExtremalImage
public import SingletonTransfer.Structure.HypergraphonJoinExtremal
public import SingletonTransfer.Structure.HypergraphonJoinEquivalence

/-!
# Extremal profiles represented by genuine measurable kernels

This set explicitly requires a genuine kernel representation on some
probability space. It is distinct from the previously defined finite-limit
`extremalProfiles`; only the proved inclusion into that space is used.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory Set

universe u v w
variable {k : ℕ} {ι : Type v} {C : ι → Type w}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Profiles represented by actual extremal free kernels. The vertex
probability space may vary with the represented profile. -/
def kernelExtremalProfiles (F : ∀ i, KGraph k (C i)) : Set (HomProfile k) :=
  {p | ∃ Ω : Type u, ∃ m : MeasurableSpace Ω,
    let _ := m
    ∃ μ : Measure Ω, ∃ hμ : IsProbabilityMeasure μ,
      let _ := hμ
      ∃ W : Hypergraphon k Ω,
        (∀ i, W.homDensity μ (F i) = 0) ∧
        W.edgeDensity μ = OrdinaryDensity.density F ∧ W.homProfile μ = p}

namespace Hypergraphon

variable {Ω : Type u} [MeasurableSpace Ω]

/-- A genuine extremal kernel gives membership without any inverse
representation principle. -/
theorem homProfile_mem_kernelExtremalProfiles (W : Hypergraphon k Ω)
    (F : ∀ i, KGraph k (C i)) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hfree : ∀ i, W.homDensity μ (F i) = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density F) :
    W.homProfile μ ∈ kernelExtremalProfiles.{u, v, w} F :=
  ⟨Ω, inferInstance, μ, inferInstance, W, hfree, hext, rfl⟩

end Hypergraphon

/-- Every represented extremal profile belongs to the finite-limit
extremal space, by actual kernel sampling. No converse is asserted. -/
theorem kernelExtremalProfiles_subset_extremalProfiles [Countable ι]
    (hk : 0 < k) (F : ι → FiniteGraph k) :
    kernelExtremalProfiles.{u, v, 0} (fun i => (F i).2) ⊆ extremalProfiles F := by
  rintro p ⟨Ω, m, μ, hμ, W, hfree, hext, rfl⟩
  let : MeasurableSpace Ω := m
  let : IsProbabilityMeasure μ := hμ
  exact W.homProfile_mem_extremalProfiles hk F μ hfree hext

end SingletonTransfer.Structure
