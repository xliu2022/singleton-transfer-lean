module

public import SingletonTransfer.Structure.JoinExtremalProfilesForward
public import SingletonTransfer.Structure.SamplingExtremalImage
public import SingletonTransfer.Structure.KernelProfileClosure

/-!
# The full extremal homeomorphism from an explicit representation theorem

This module retains a reusable conditional assembly: `hrep` is genuine
existence of measurable proper-subset-coordinate kernels for every finite
limit profile. The property is now proved in `ProfileKernelRepresentation`;
`ExtremalHomeomorphism` supplies the unconditional public statements.
No axiom is introduced here.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Set

universe u
variable {r q : ℕ} {ι : Type u} [Fintype ι] [Nonempty ι]

/-- Once the actual representation property is supplied, every target
extremal profile is the join of an actual source extremal finite profile. -/
theorem extremalProfiles_forbiddenGraph_eq_join_image_of_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ι → FiniteGraph (r + 3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density (fun i => (F i).2))) :
    extremalProfiles (fun _ : Unit =>
      finiteTestOf (forbiddenGraph (fun i => (F i).2) hF (by omega) q hq)) =
      joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one ''
        extremalProfiles F := by
  ext p
  constructor
  · intro hp
    obtain ⟨Ω, m, μ, hμ, W, hprofile⟩ := hrep hp.1
    let : MeasurableSpace Ω := m
    let : IsProbabilityMeasure μ := hμ
    have hzero := hp.2.1 ()
    rw [← hprofile] at hzero
    change W.homDensity μ
      (finiteTestOf (forbiddenGraph (fun i => (F i).2) hF (by omega) q hq)).2 = 0 at hzero
    rw [homDensity_finiteTestOf] at hzero
    have hext := hp.2.2
    rw [← hprofile] at hext
    change W.homDensity μ (edgeGraph (r + 3)) = _ at hext
    rw [homDensity_edgeGraph, density_finiteTestOf] at hext
    rw [← hprofile]
    exact W.extremal_kernel_profile_mem_join_image F hF q hq M μ hzero hext
  · rintro ⟨p, hp, rfl⟩
    exact joinProfile_mem_extremalProfiles F (by omega) hF hq M hp

/-- The complete homeomorphism, with its explicit representation dependency
visible in the statement rather than hidden in a global axiom. -/
def extremalProfiles_joinHomeomorph_of_representation
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ι → FiniteGraph (r + 3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density (fun i => (F i).2))) :
    extremalProfiles F ≃ₜ extremalProfiles (fun _ : Unit =>
      finiteTestOf (forbiddenGraph (fun i => (F i).2) hF (by omega) q hq)) :=
  ((isClosedEmbedding_joinProfile q M.dataMass M.rootMass M.data_pos
    M.root_pos.le M.sum_one).isEmbedding.homeomorphImage (extremalProfiles F)).trans
    (Homeomorph.setCongr
      (extremalProfiles_forbiddenGraph_eq_join_image_of_representation hrep F hF hq M).symm)

theorem extremalProfiles_joinHomeomorph_of_representation_apply
    (hrep : limitProfiles (r + 3) ⊆ kernelProfiles (r + 3))
    (F : ι → FiniteGraph (r + 3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density (fun i => (F i).2)))
    (p : extremalProfiles F) :
    (extremalProfiles_joinHomeomorph_of_representation hrep F hF hq M p).val =
      joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p.val := rfl

end SingletonTransfer.Structure
