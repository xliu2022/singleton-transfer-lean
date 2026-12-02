module

public import SingletonTransfer.Reduced.CoordinateRoundConstraints

/-!
# One local sampling round advances both coordinate-degree invariants

Every admissible new profile has one unique new round. If that round is
the fixed coordinate, avoidance of an old bad-color set gives the bound.
Otherwise, the direct sample test or its exceptional-color version applies.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open Reduced.Sampling Reduced.Rounds SamplingProbability

universe u
variable {r t : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

theorem coordinateRoundInvariant_advance (R : ReducedGraph 3 I)
    (σ : R.RoundSamples t) (ht : 0 < t) {j : ℕ} (hjr : j ≤ r)
    (S : ∀ X, Fin t → Fin (R.size X)) {d δ η : ℝ}
    (hδ : 0 ≤ δ) (hη : 0 ≤ η) {Q : Finset I}
    (hprior : R.CoordinateRoundInvariant σ d δ η j Q)
    (hS : ∀ e : Face 3 I, e.val ⊆ Q → ∀ h : Fin 3,
      R.LocalCoordinateRoundGood σ r j d δ η e h
        (S (KGraph.faceTuple e.val e.property h))) :
    R.CoordinateRoundInvariant (Function.update σ j S) d δ η (j + 1) Q := by
  have hloss : d - (j + 1 : ℕ) * δ ≤ d - j * δ := by
    push_cast
    nlinarith only [hδ]
  have hbadloss : (j : ℝ) * η ≤ (j + 1 : ℕ) * η := by
    push_cast
    nlinarith only [hη]
  intro e he ν hν
  rcases admissible_succ_cases hν with hold | ⟨h, hh, hzero, _hcount, _hrest⟩
  · constructor
    · intro i hi
      rw [R.coordinateBadFraction_update_of_le σ j S e ν hold.1]
      exact (R.coordinateBadFraction_mono σ e ν i hloss).trans
        (((hprior e he ν hold).1 i hi).trans hbadloss)
    · intro i hi a
      have hindex : ν i - 1 ≠ j := by have := hold.1 i; omega
      rw [Function.update_of_ne hindex,
        R.mixedCoordinateDegree_update_of_le σ j S e ν hold.1]
      exact hloss.trans ((hprior e he ν hold).2 i hi a)
  · have hrest (l : Fin 3) (hl : l ≠ h) : ν l ≤ j := by
      simpa only [Function.update_of_ne hl] using hzero.1 l
    let π : CoordinateRoundProfile r :=
      fun l => ⟨Function.update ν h 0 l, lt_of_le_of_lt (hzero.1 l) (Nat.lt_succ_of_le hjr)⟩
    have hgood := hS e he h
    have hthreshold : d - (j + 1 : ℕ) * δ = (d - j * δ) - δ := by push_cast; ring
    constructor
    · intro i hi
      have hih : i ≠ h := by intro heq; subst i; omega
      have hdev := hgood.2.1 (i, π)
      change finiteProb (fun c =>
        average (R.coordinateReplacementTest σ e (Function.update ν h 0) i h c ∘
          S (KGraph.faceTuple e.val e.property h)) ≤
        average (R.coordinateReplacementTest σ e (Function.update ν h 0) i h c) - δ) < η at hdev
      simp only [R.coordinateReplacementTest_update_zero] at hdev
      have hcompare := bad_color_fraction_after_sample
        (fun c => R.coordinateReplacementTest σ e ν i h c)
        (S (KGraph.faceTuple e.val e.property h)) (d := d - j * δ) (δ := δ)
      simp only [R.sampled_coordinateReplacementTest σ ht j S e ν i h hh hrest,
        R.average_coordinateReplacementTest σ ht] at hcompare hdev
      have hbase := (hprior e he (Function.update ν h 0) hzero).1 i
        (by simpa only [Function.update_of_ne hih] using hi)
      unfold coordinateBadFraction at hbase ⊢
      rw [hthreshold]
      exact hcompare.trans (by
        have hsum := add_le_add hbase hdev.le
        push_cast
        nlinarith only [hsum])
    · intro i hi a
      by_cases hih : i = h
      · subst i
        have havoid := hgood.2.2 π a
        have hdeg : d - j * δ ≤ R.mixedCoordinateDegree σ e (Function.update ν h 0) h
            (S (KGraph.faceTuple e.val e.property h) a) := by
          apply le_of_not_gt
          intro hlt
          exact havoid ⟨hzero, Function.update_self h 0 ν, hlt⟩
        rw [hh, Nat.add_sub_cancel, Function.update_self,
          R.new_fixed_mixedCoordinateDegree σ ht j S e ν h hh hrest]
        exact hloss.trans hdeg
      · have hindex : ν i - 1 ≠ j := by have := hrest i hih; omega
        have hstep := hgood.1 (i, π, a)
        change average (R.coordinateReplacementTest σ e (Function.update ν h 0) i h
          (σ (Function.update ν h 0 i - 1) (KGraph.faceTuple e.val e.property i) a)) - δ <
          average (R.coordinateReplacementTest σ e (Function.update ν h 0) i h
            (σ (Function.update ν h 0 i - 1) (KGraph.faceTuple e.val e.property i) a) ∘
              S (KGraph.faceTuple e.val e.property h)) at hstep
        simp only [Function.update_of_ne hih, R.coordinateReplacementTest_update_zero] at hstep
        rw [R.average_coordinateReplacementTest σ ht,
          R.sampled_coordinateReplacementTest σ ht j S e ν i h hh hrest] at hstep
        have hbase := (hprior e he (Function.update ν h 0) hzero).2 i
          (by simpa only [Function.update_of_ne hih] using hi) a
        simp only [Function.update_of_ne hih] at hbase
        rw [Function.update_of_ne hindex, hthreshold]
        linarith only [hbase, hstep]

end SingletonTransfer.ReducedGraph
