module

public import SingletonTransfer.Weighted.PrescribedMarginalDistance
public import SingletonTransfer.Reduced.SamplingProducts

/-!
# The actual simultaneous experiment for distinct coordinate pins

Each coordinate is a uniformly chosen injection completing its prescribed
values. The number of prescribed values over all coordinates is exactly
the number of pins, independently of the number of factors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.PinnedProduct

open Finset WeightedKernel Reduced.Sampling PrescribedInjection
open scoped BigOperators

universe u v

variable {k : ℕ} {I : Type u} {X : Type v}
  [Fintype I] [DecidableEq I] [Fintype X] [DecidableEq X]

def positions (pins : Fin k ↪ I × X) (i : I) : Finset (Fin k) :=
  univ.filter (fun p => (pins p).1 = i)

omit [Fintype I] [Fintype X] [DecidableEq X] in
@[simp] theorem mem_positions (pins : Fin k ↪ I × X) (i : I) (p : Fin k) :
    p ∈ positions pins i ↔ (pins p).1 = i := by simp [positions]

def values (pins : Fin k ↪ I × X) (i : I) : positions pins i ↪ X where
  toFun p := (pins p.val).2
  inj' := by
    intro p q hpq
    apply Subtype.ext
    apply pins.injective
    exact Prod.ext ((mem_positions pins i p.val).mp p.property |>.trans
      ((mem_positions pins i q.val).mp q.property).symm) hpq

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem card_positions_le (pins : Fin k ↪ I × X) (i : I) : (positions pins i).card ≤ k := by
  simpa using (card_le_univ (positions pins i))

omit [Fintype X] [DecidableEq X] in
theorem sum_card_positions (pins : Fin k ↪ I × X) :
    (∑ i, (positions pins i).card) = k := by
  simpa only [positions, mem_univ, filter_true, card_univ, Fintype.card_fin] using
    (sum_card_fiberwise_eq_card_filter (univ : Finset (Fin k))
      (univ : Finset I) (fun p => (pins p).1))

abbrev Sample (pins : Fin k ↪ I × X) := ∀ i, Completions (values pins i)

def point (pins : Fin k ↪ I × X) (a : Sample pins) (p : Fin k) : I → X :=
  fun i => (a i).val p

def weight (pins : Fin k ↪ I × X) : Sample pins → ℝ :=
  piWeight (fun i => uniformWeight (Completions (values pins i)))

theorem weight_probability (pins : Fin k ↪ I × X) (horder : k ≤ Fintype.card X) :
    Palette.IsProbabilityWeight (weight pins) := by
  let instSamples (i : I) : Nonempty (Completions (values pins i)) :=
    nonempty_completions _ (by simpa using horder)
  exact isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)

omit [Fintype I] [Fintype X] [DecidableEq X] in
theorem point_pinned (pins : Fin k ↪ I × X) (a : Sample pins) (p : Fin k) :
    point pins a p (pins p).1 = (pins p).2 :=
  (a (pins p).1).property ⟨p, (mem_positions pins _ p).mpr rfl⟩

theorem mean_point (pins : Fin k ↪ I × X) (p : Fin k) (f : (I → X) → ℝ) :
    mean (weight pins) (fun a => f (point pins a p)) =
      mean (piWeight (fun i => marginal (values pins i) p)) f := by
  unfold marginal
  rw [← pushWeight_pi_map, mean_pushWeight]
  rfl

end SingletonTransfer.PinnedProduct
