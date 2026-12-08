module

public import SingletonTransfer.Structure.FiniteGraphKernel

/-!
# The precise closure relation between finite profiles and genuine kernels

Every finite profile is represented by an actual finite atomic kernel,
and every actual kernel profile is a limit of finite profiles by sampling.
Consequently the two classes have the same closure.  This does not assert
that the class of represented profiles itself is closed, and hence does
not invoke an unproved inverse representation theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory Set

/-- Genuine kernel profiles on ordinary probability spaces.  A measurable
function satisfying the hypergraphon conditions must actually be supplied. -/
def kernelProfiles (k : ℕ) : Set (HomProfile k) :=
  {p | ∃ Ω : Type, ∃ m : MeasurableSpace Ω,
    let _ := m
    ∃ μ : Measure Ω, ∃ hμ : IsProbabilityMeasure μ,
      let _ := hμ
      ∃ W : Hypergraphon k Ω, W.homProfile μ = p}

theorem homProfile_mem_kernelProfiles {k : ℕ} {Ω : Type} [MeasurableSpace Ω]
    (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homProfile μ ∈ kernelProfiles k :=
  ⟨Ω, inferInstance, μ, inferInstance, W, rfl⟩

theorem finiteProfiles_subset_kernelProfiles (k : ℕ) :
    finiteProfiles k ⊆ kernelProfiles k := by
  rintro p ⟨n, hn, G, rfl⟩
  rw [← finiteGraphTemplate_profile G hn]
  exact homProfile_mem_kernelProfiles (finiteGraphTemplate G hn).kernel
    (finiteGraphTemplate G hn).measure

theorem kernelProfiles_subset_limitProfiles {k : ℕ} (hk : 0 < k) :
    kernelProfiles k ⊆ limitProfiles k := by
  rintro p ⟨Ω, m, μ, hμ, W, rfl⟩
  let : MeasurableSpace Ω := m
  let : IsProbabilityMeasure μ := hμ
  exact W.homProfile_mem_limitProfiles hk μ

/-- The inverse inclusion is proved separately in `ProfileKernelRepresentation`.
This closure equality is independent of that inverse representation proof. -/
theorem closure_kernelProfiles_eq_limitProfiles {k : ℕ} (hk : 0 < k) :
    closure (kernelProfiles k) = limitProfiles k := by
  apply le_antisymm
  · exact closure_minimal (kernelProfiles_subset_limitProfiles hk) isClosed_closure
  · exact closure_mono (finiteProfiles_subset_kernelProfiles k)

end SingletonTransfer.Structure
