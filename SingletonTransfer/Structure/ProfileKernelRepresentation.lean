module

public import SingletonTransfer.Structure.HypergraphonFromSubsetModelHom
public import SingletonTransfer.Structure.FrozenArrayProfileMoments
public import SingletonTransfer.Structure.KernelProfileClosure

/-!
# Genuine hypergraphon representation of every finite limit profile

The finite profile determines an actual exchangeable dissociated infinite
graph law. Its proved subset-coordinate representation can have the global
coordinate fixed. Integrating the actual independent full-edge coordinates
gives a symmetric measurable hypergraphon on the unit interval. The finite
graph moments of that actual kernel recover every original profile entry.

Representation is the conclusion of this construction. No representation
oracle, latent independence assumption, or law-matching structure field is
used. For positive rank this identifies the genuine kernel profiles with
the entire closed space of finite limit profiles.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory Set
open scoped unitInterval

variable {k : ℕ}

/-- A frozen model of the actual ranked graph law yields a genuine
unit-interval hypergraphon with exactly the original finite hom profile. -/
theorem homProfile_toHypergraphon_of_frozen_rankedLaw
    (M : ExchangeableArray.SubsetArrayModel k Bool) (a : I)
    (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (hM : M.frozenSampleLaw a ℕ = InducedProfile.rankedGraphLaw p hp) :
    (M.toHypergraphon a).homProfile (volume : Measure I) = p := by
  funext A
  apply Subtype.ext
  change (M.toHypergraphon a).homDensity (volume : Measure I) A.2 = (p A : ℝ)
  exact (M.toHypergraphon_homDensity_eq_frozenSampleLaw a A.2).trans
    (InducedProfile.frozenSampleLaw_real_allEdgesTrue_finiteGraph M a p hp hM A)

/-- Every finite hom-density limit is represented by an actual symmetric
measurable hypergraphon on the standard unit-interval probability space.
The construction also handles rank zero; no positivity assumption is needed
for this direction. -/
theorem exists_hypergraphon_of_mem_limitProfiles (p : HomProfile k)
    (hp : p ∈ limitProfiles k) :
    ∃ W : Hypergraphon k I, W.homProfile (volume : Measure I) = p := by
  obtain ⟨M, a, _, hM⟩ := InducedProfile.exists_frozenModel_rankedGraphLaw p hp
  exact ⟨M.toHypergraphon a, homProfile_toHypergraphon_of_frozen_rankedLaw M a p hp hM⟩

/-- The previously defined closed space of finite profiles consists of
genuine kernel profiles, by the actual representation construction. -/
theorem limitProfiles_subset_kernelProfiles_allRanks (k : ℕ) :
    limitProfiles k ⊆ kernelProfiles k := by
  intro p hp
  obtain ⟨W, hW⟩ := exists_hypergraphon_of_mem_limitProfiles p hp
  exact hW ▸ homProfile_mem_kernelProfiles W (volume : Measure I)

/-- Positive-rank interface for the general representation inclusion,
matching the positive-rank sampling and extremal-profile interfaces. -/
theorem limitProfiles_subset_kernelProfiles (_hk : 0 < k) :
    limitProfiles k ⊆ kernelProfiles k :=
  limitProfiles_subset_kernelProfiles_allRanks k

/-- At every positive rank, the actual represented profiles are exactly
the limits of finite homomorphism-density profiles. -/
theorem kernelProfiles_eq_limitProfiles (hk : 0 < k) :
    kernelProfiles k = limitProfiles k :=
  Set.Subset.antisymm (kernelProfiles_subset_limitProfiles hk)
    (limitProfiles_subset_kernelProfiles hk)

/-- The class of genuine kernel profiles is closed at positive rank. -/
theorem isClosed_kernelProfiles (hk : 0 < k) : IsClosed (kernelProfiles k) := by
  rw [kernelProfiles_eq_limitProfiles hk]
  exact isClosed_closure

/-- Genuine kernel profiles form a compact space at positive rank. -/
theorem isCompact_kernelProfiles (hk : 0 < k) : IsCompact (kernelProfiles k) := by
  rw [kernelProfiles_eq_limitProfiles hk]
  exact isCompact_limitProfiles k

end SingletonTransfer.Structure
