module

public import SingletonTransfer.Regularity.ProfileSampling

/-!
# Exact bad-profile fractions after fixing a lower profile

Any actual product decomposition of complete profiles splits the uniform
bad-profile fraction into the average of the conditional top-section
fractions. This is an exact finite identity, with no alphabet factor.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ProfileSampling

open scoped BigOperators
open Reduced.Sampling WeightedKernel

universe u v w

attribute [local instance] Classical.propDecidable

variable {L : Type u} {T : Type v} {F : Type w}
  [Fintype L] [Fintype T] [Fintype F]

/-- Actual bad top sections above one fixed lower profile. -/
def badSections (extend : L × T ≃ F) (bad : Finset F) (p : L) : Finset T :=
  Finset.univ.filter fun t => extend (p, t) ∈ bad

omit [Fintype L] [Fintype F] in
@[simp] theorem mem_badSections (extend : L × T ≃ F) (bad : Finset F) (p : L) (t : T) :
    t ∈ badSections extend bad p ↔ extend (p, t) ∈ bad := by
  simp only [badSections, Finset.mem_filter, Finset.mem_univ, true_and]

/-- Uniform averaging of all lower profiles exactly recovers the full
bad-profile fraction. -/
theorem average_badSections_fraction (extend : L × T ≃ F) (bad : Finset F) :
    average (fun p : L => ProfileMass.fraction (badSections extend bad p)) =
      ProfileMass.fraction bad := by
  have hinner (p : L) : ProfileMass.fraction (badSections extend bad p) =
      average (fun t : T => indicator bad (extend (p, t))) := by
    rw [← average_indicator]
    apply congrArg average
    funext t
    simp only [indicator, mem_badSections]
  simp_rw [hinner]
  rw [← average_prod (fun z : L × T => indicator bad (extend z))]
  exact (average_equiv extend (indicator bad)).trans (average_indicator bad)

end SingletonTransfer.Regularity.ProfileSampling
