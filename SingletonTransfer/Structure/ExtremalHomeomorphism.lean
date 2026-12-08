module

public import SingletonTransfer.Structure.ProfileKernelRepresentation
public import SingletonTransfer.Structure.HomeomorphismAssumingRepresentation

/-!
# The unconditional homeomorphism of the full extremal limit spaces

The actual subset-coordinate representation theorem supplies the kernel
of every finite-limit profile. The previously established measurable
classification and join embedding therefore apply to the entire extremal
spaces, without a representation hypothesis in the public statements.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open KGraph Hypergraphon MeasureTheory Set

universe u
variable {r q : ℕ} {ι : Type u} [Fintype ι] [Nonempty ι]

/-- Every extremal target finite limit is the actual canonical join of
an extremal source finite limit. -/
theorem extremalProfiles_forbiddenGraph_eq_join_image
    (F : ι → FiniteGraph (r + 3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density (fun i => (F i).2))) :
    extremalProfiles (fun _ : Unit =>
      finiteTestOf (forbiddenGraph (fun i => (F i).2) hF (by omega) q hq)) =
      joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one ''
        extremalProfiles F :=
  extremalProfiles_forbiddenGraph_eq_join_image_of_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF hq M

/-- The canonical join is a homeomorphism on the full extremal spaces. -/
def extremalProfiles_joinHomeomorph
    (F : ι → FiniteGraph (r + 3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density (fun i => (F i).2))) :
    extremalProfiles F ≃ₜ extremalProfiles (fun _ : Unit =>
      finiteTestOf (forbiddenGraph (fun i => (F i).2) hF (by omega) q hq)) :=
  extremalProfiles_joinHomeomorph_of_representation
    (limitProfiles_subset_kernelProfiles (by omega)) F hF hq M

/-- The homeomorphism is precisely the already defined join on all
homomorphism-density coordinates. -/
theorem extremalProfiles_joinHomeomorph_apply
    (F : ι → FiniteGraph (r + 3)) (hF : ∀ i, (F i).2.edges.Nonempty)
    (hq : forbiddenThreshold (r + 3) (fun i => Fin (F i).1) ≤ q)
    (M : OptimalJoinMasses q (r + 3) (OrdinaryDensity.density (fun i => (F i).2)))
    (p : extremalProfiles F) :
    (extremalProfiles_joinHomeomorph F hF hq M p).val =
      joinProfile q M.dataMass M.rootMass M.data_pos.le M.root_pos.le M.sum_one p.val := rfl

end SingletonTransfer.Structure
