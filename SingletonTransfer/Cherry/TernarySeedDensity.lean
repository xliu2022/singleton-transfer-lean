module

public import SingletonTransfer.Cherry.TernarySeedObstruction
public import SingletonTransfer.Density.CherryPaletteLower

/-! Every fixed pair of colours has exactly one allowed completion in
the explicit F₃ palette. Its uniform weight therefore witnesses 1/3. -/

@[expose] public section

namespace SingletonTransfer.CherrySeed

open Palette WeightedKernel TestSystem
open scoped BigOperators

theorem sum_completeTuple {k : ℕ} {A : Type*} [AddCommMonoid A]
    (f : Fin k) (x : OtherPositions f → A) (v : A) :
    (∑ i, completeTuple f x v i) = v+∑ i, x i := by
  rw [Fintype.sum_eq_add_sum_subtype_ne _ f]
  simp only [completeTuple_free,completeTuple_other]

theorem ternary_completionSet (f : Fin 3) (x : OtherPositions f → ZMod 3) :
    ternaryPalette.completionSet f x = {1-∑ i, x i} := by
  ext v
  rw [mem_completionSet,mem_ternaryPalette,Finset.mem_singleton,sum_completeTuple]
  exact eq_sub_iff_add_eq.symm

theorem ternary_probability : IsProbabilityWeight (fun _ : ZMod 3 => (1/3 : ℝ)) := by
  refine ⟨fun _ => by norm_num, ?_⟩
  norm_num [Finset.sum_const,ZMod.card]

theorem ternary_completionDegree :
    ternaryPalette.CompletionDegreeAtLeast (fun _ => (1/3 : ℝ)) (1/3) := by
  intro f x
  rw [ternary_completionSet]
  simp only [mass,Finset.sum_singleton,le_refl]

theorem ternary_deficient :
    Deficient (FaceFamily.palette (fun _ : Unit => KGraph.cliqueFive)) ternaryPalette := by
  intro j
  change ¬ Nonempty (Hom (KGraph.cliqueFive.relabel j.2).facePalette ternaryPalette)
  have he : KGraph.cliqueFive.relabel j.2 = KGraph.cliqueFive := by
    convert KGraph.cliqueFive_relabel (show Fin 5 ≃ Fin 5 from j.2) using 1
    rfl
  rw [he]
  exact no_cliqueFive_colouring

theorem one_third_le_cliqueFive_cherry_density :
    (1/3 : ℝ) ≤ CherryDensity.density (fun _ : Unit => KGraph.cliqueFive) :=
  CherryDensity.le_density_of_weighted_palette (fun _ : Unit => KGraph.cliqueFive)
    (fun _ => KGraph.cliqueFive_edges_nonempty) ternaryPalette (fun _ => 1/3)
    ternary_probability ternary_completionDegree ternary_deficient

end SingletonTransfer.CherrySeed
