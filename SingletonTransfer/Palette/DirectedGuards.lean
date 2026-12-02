module

public import SingletonTransfer.Palette.CompletionSampling
public import SingletonTransfer.Palette.DirectedPairs

/-! An actual auxiliary vertex set extends every ordered pair of the full relation. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open TestSystem Finset

universe u v
variable {V : Type u} {X : Type v} [Fintype V] [Fintype X]
attribute [local instance] Classical.propDecidable

def GuardCompletionAtLeast (P : Palette 3 V) (g : X → V) (d : ℝ) : Prop :=
  ∀ f (x : OtherPositions f → V), Function.Injective x →
    d ≤ ((univ.filter fun a : X => completeTuple f x (g a) ∈ P.tuples).card : ℝ)

omit [Fintype V] in
theorem GuardCompletionAtLeast.restricted {P : Palette 3 V} {g : X → V} {d : ℝ}
    (hP : P.GuardCompletionAtLeast g d) (hg : Function.Injective g) :
    (P.clone g).HasMinCodegree d := by
  intro f x hx
  have he : (P.clone g).completionSet f x =
      univ.filter (fun a : X => completeTuple f (g ∘ x) (g a) ∈ P.tuples) := by
    ext a
    simp only [mem_completionSet,mem_clone,mem_filter,mem_univ,true_and,completeTuple_comp]
  rw [he]
  exact hP f (g ∘ x) (hg.comp hx)

omit [Fintype V] in
theorem GuardCompletionAtLeast.third {P : Palette 3 V} {g : X → V} {d : ℝ}
    (hP : P.GuardCompletionAtLeast g d) {u v : V} (huv : u ≠ v) :
    d ≤ ((univ.filter (fun a : X => ![u,v,g a] ∈ P.tuples)).card : ℝ) := by
  have h := hP (2 : Fin 3) (![u,v] ∘ (finSuccAboveEquiv (2 : Fin 3)).symm)
    (((injective_pair_iff u v).mpr huv).comp (finSuccAboveEquiv (2 : Fin 3)).symm.injective)
  simpa only [completeTuple_pair_last] using h

end SingletonTransfer.Palette
