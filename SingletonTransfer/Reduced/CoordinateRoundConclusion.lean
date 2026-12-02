module

public import SingletonTransfer.Reduced.CoordinateRoundIteration
public import SingletonTransfer.Reduced.RoundConclusion
public import SingletonTransfer.Reduced.FixedRoundCollisions

/-!
# Concatenating rounds while preserving every coordinate degree

Fixing one labelled occurrence fixes its round and position. The remaining
round choices are injective except for a fraction at most `3/r`, and every
injective choice satisfies the sampled-color invariant. This gives the
required minimum degree for every actual concatenated sample occurrence.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open WeightedKernel Reduced.Sampling Reduced.Rounds

universe u
variable {r t m : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

theorem mixedCoordinateDegree_positive_profile (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (e : Face 3 I) (w : Fin 3 → Fin r)
    (i : Fin 3) (c : Fin (R.size (KGraph.faceTuple e.val e.property i))) :
    R.mixedCoordinateDegree σ e (fun l => (w l).val + 1) i c =
      average (fun a : Fin 3 → Fin t => indicator (R.tuples e)
        (Function.update (fun l => σ (w l).val (KGraph.faceTuple e.val e.property l) (a l)) i c)) := by
  change mean (piWeight (fun l => Palette.pushWeight
    (σ (w l).val (KGraph.faceTuple e.val e.property l)) (uniformWeight (Fin t))))
    (fun x => indicator (R.tuples e) (Function.update x i c)) = _
  exact mean_pi_push_uniform _ _

/-- The concatenated conditional degree is the exact average of its
mixed-round conditional degrees with the same prescribed actual color. -/
theorem concatenated_coordinateDegree_eq_round_average (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (hr : 0 < r) (ht : 0 < t)
    (e : Face 3 I) (i : Fin 3) (a : Fin (r * t)) :
    Palette.conditionalDegree (R.sampledConstituents (R.concatenateRounds σ r) e)
      (uniformWeight (Fin (r * t))) i a =
      average (fun w : Fin 3 → Fin r =>
        R.mixedCoordinateDegree σ e (fun l => (w l).val + 1) i
          (R.concatenateRounds σ r (KGraph.faceTuple e.val e.property i) a)) := by
  rw [R.sampledConstituents_coordinateDegree _ (Nat.mul_pos hr ht)]
  change mean (piWeight (fun l => Palette.pushWeight
    (concatenate (fun j : Fin r => σ j.val (KGraph.faceTuple e.val e.property l)))
      (uniformWeight (Fin (r * t)))))
    (fun x => indicator (R.tuples e) (Function.update x i
      (R.concatenateRounds σ r (KGraph.faceTuple e.val e.property i) a))) = _
  rw [mean_concatenated_samples]
  apply congrArg average
  funext w
  exact (R.mixedCoordinateDegree_positive_profile σ e w i _).symm

/-- Every actual sampled occurrence retains the common degree lower bound
up to the round loss and the three possible collisions with its fixed round. -/
theorem CoordinateRoundInvariant.concatenated_coordinateDegree_lower
    {R : ReducedGraph 3 I} {σ : R.RoundSamples t} {d δ η : ℝ} {Q : Finset I}
    (hR : R.CoordinateRoundInvariant σ d δ η r Q)
    (hr : 0 < r) (ht : 0 < t) (hd : d ≤ 1) (hδ : 0 ≤ δ)
    (e : Face 3 I) (he : e.val ⊆ Q) (i : Fin 3) (a : Fin (r * t)) :
    d - r * δ - 3 / (r : ℝ) ≤
      Palette.conditionalDegree (R.sampledConstituents (R.concatenateRounds σ r) e)
        (uniformWeight (Fin (r * t))) i a := by
  obtain ⟨⟨b, z⟩, rfl⟩ := finProdFinEquiv.surjective a
  rw [R.concatenated_coordinateDegree_eq_round_average σ hr ht]
  change d - r * δ - 3 / (r : ℝ) ≤ average (fun w : Fin 3 → Fin r =>
    R.mixedCoordinateDegree σ e (fun l => (w l).val + 1) i
      (concatenate (fun j : Fin r => σ j.val (KGraph.faceTuple e.val e.property i))
        (finProdFinEquiv (b, z))))
  rw [concatenate_prod]
  apply average_fixed_round_lower hr i b
  · have hprod : 0 ≤ (r : ℝ) * δ := mul_nonneg (Nat.cast_nonneg r) hδ
    linarith only [hd, hprod]
  · intro w
    exact (R.mixedCoordinateDegree_mem_Icc σ ht e _ i _).1
  · intro w hw
    let ν : Fin 3 → ℕ := fun l => (Function.update w i b l).val + 1
    have hν : Admissible r ν := admissible_of_injective_rounds (Function.update w i b) hw
    have hbound := (hR e he ν hν).2 i (by simp only [ν, Function.update_self]; omega) z
    simp only [ν, Function.update_self, Nat.add_sub_cancel] at hbound
    have heq := R.mixedCoordinateDegree_profile_congr σ ht e
      (fun l => (w l).val + 1) ν i (σ b.val (KGraph.faceTuple e.val e.property i) z)
      (fun l hli => by simp only [ν, Function.update_of_ne hli])
    exact heq.symm ▸ hbound

/-- Every constituent of the increasing restriction has the same minimum
coordinate degree, with no dependence on the final number of indices. -/
theorem CoordinateRoundInvariant.concatenated_coordinateDense
    {R : ReducedGraph 3 I} {σ : R.RoundSamples t} {d δ η : ℝ} {Q : Finset I}
    (hR : R.CoordinateRoundInvariant σ d δ η r Q)
    (hr : 0 < r) (ht : 0 < t) (hd : d ≤ 1) (hδ : 0 ≤ δ) (hQ : Q.card = m) :
    (ofConstituents (R.concatenatedConstituents σ r Q hQ) (Nat.mul_pos hr ht)).CoordinateDense
      (d - r * δ - 3 / (r : ℝ)) := by
  apply (ofConstituents_coordinateDense_iff _ _ _).mpr
  intro e i a _
  apply hR.concatenated_coordinateDegree_lower hr ht hd hδ
  intro x hx
  obtain ⟨y, _, rfl⟩ := Finset.mem_map.mp hx
  exact Q.orderEmbOfFin_mem hQ y

end SingletonTransfer.ReducedGraph
