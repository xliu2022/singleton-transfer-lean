module

public import SingletonTransfer.Reduced.ExtensionTests
public import SingletonTransfer.Reduced.RoundProfiles
public import SingletonTransfer.Reduced.SimultaneousSampling

/-!
# One simultaneous round preserves all mixed-density bounds

The profile family tested by concentration is the full finite family of
round-label vectors. Every admissible new profile has one newly sampled
coordinate; deleting that coordinate's label gives the preceding invariant.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open WeightedKernel Reduced.Sampling Reduced.Rounds

universe u

attribute [local instance] Classical.propDecidable

variable {k t : ℕ} {I : Type u} [LinearOrder I]

/-- After `j` rounds, each admissible profile loses at most `δ` for each
coordinate that has been sampled. -/
def RoundInvariant (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (d δ : ℝ) (j : ℕ) (Q : Finset I) : Prop :=
  ∀ e : Face k I, e.val ⊆ Q → ∀ ν : Fin k → ℕ, Admissible j ν →
    d - δ * (positiveCount ν : ℝ) ≤ R.mixedDensity σ e ν

/-- Restricting the surviving index set preserves the round invariant. -/
theorem RoundInvariant.mono {R : ReducedGraph k I} {σ : R.RoundSamples t}
    {d δ : ℝ} {j : ℕ} {Q M : Finset I}
    (h : R.RoundInvariant σ d δ j Q) (hMQ : M ⊆ Q) :
    R.RoundInvariant σ d δ j M :=
  fun e he ν hν => h e (he.trans hMQ) ν hν

/-- The unsampled invariant is precisely the original density bound. -/
theorem UniformDense.roundInvariant_zero {R : ReducedGraph k I} {d : ℝ}
    (hR : R.UniformDense d) (σ : R.RoundSamples t) (δ : ℝ) (Q : Finset I) :
    R.RoundInvariant σ d δ 0 Q := by
  intro e _ ν hν
  have hz : ν = fun _ => 0 := funext fun i => Nat.eq_zero_of_le_zero (hν.1 i)
  rw [hz]
  simpa [positiveCount] using hR.mixed_zero_lower σ e

/-- Full `k`-coordinate round profiles fit the exponential budget with
base `r^k`; unused profiles only enlarge the family of tests. -/
theorem round_profile_card_le {k r : ℕ} (hk : 3 ≤ k) (hr : 0 < r) :
    Fintype.card (Fin k → Fin r) ≤ (r ^ k) ^ (k - 1) := by
  simp only [Fintype.card_fun, Fintype.card_fin]
  have hbase : 1 ≤ r ^ k := Left.one_le_pow_of_le (by omega : 1 ≤ r) k
  simpa only [pow_one] using pow_le_pow_right' hbase (by omega : 1 ≤ k - 1)

/-- A sufficiently large surviving set admits one new sample per face so
that every mixed-density invariant remains valid for the next round.
The threshold is independent of the reduced graph and the preceding samples. -/
theorem exists_round_step_subset {k r t : ℕ}
    (hk : 3 ≤ k) (hr : 0 < r) (ht : 0 < t) {δ : ℝ} (hδ : 0 ≤ δ)
    (hbudget : ((r ^ k : ℕ) : ℝ) ^ (k - 1) * Real.exp (-2 * δ ^ 2 * t) ≤
      1 / (3 * (k : ℝ)))
    (m : ℕ) (hkm : k ≤ m) :
    ∃ N₀ : ℕ, ∀ (I : Type u) [LinearOrder I] (Q : Finset I), N₀ ≤ Q.card →
      ∀ (R : ReducedGraph k I) (σ : R.RoundSamples t) (j : ℕ), j < r →
        ∀ d : ℝ, R.RoundInvariant σ d δ j Q →
          ∃ M : Finset I, M ⊆ Q ∧ M.card = m ∧
            ∃ S : ∀ X, Fin t → Fin (R.size X),
              R.RoundInvariant (Function.update σ j S) d δ (j + 1) M := by
  obtain ⟨N₀, hN₀⟩ :=
    exists_simultaneous_samples_subset_of_budget (r := r ^ k) hk hkm ht hδ hbudget
  refine ⟨N₀, ?_⟩
  intro I _ Q hQ R σ j hj d hprior
  let : ∀ X : Face (k - 1) I, Nonempty (Fin (R.size X)) :=
    fun X => ⟨⟨0, R.size_pos X⟩⟩
  let f (X : Face (k - 1) I) (z : I) (a : Fin k → Fin r) : Fin (R.size X) → ℝ :=
    R.extensionTest σ (by omega : 0 < k) X z (fun i => (a i).val)
  obtain ⟨M, hMQ, hM, S, hS⟩ := hN₀ I Q hQ (fun X => Fin (R.size X))
    (fun _ _ => Fin k → Fin r) f
    (fun X z a c => R.extensionTest_mem_Icc σ ht (by omega : 0 < k) X z _ c)
    (fun _ _ _ => round_profile_card_le hk hr)
  refine ⟨M, hMQ, hM, S, ?_⟩
  intro e he ν hν
  rcases admissible_succ_cases hν with hold | ⟨i, hi, hzero, hcount, _⟩
  · rw [R.mixedDensity_update_of_le σ j S e ν hold.1]
    exact hprior e (he.trans hMQ) ν hold
  · let a : Fin k → Fin r :=
      fun l => ⟨Function.update ν i 0 l, lt_of_le_of_lt (hzero.1 l) hj⟩
    have hXM : (KGraph.faceTuple e.val e.property i).val ⊆ M :=
      (KGraph.faceTuple_subset e.val e.property i).trans he
    have hzM : e.val.orderEmbOfFin e.property i ∈ M :=
      he (e.val.orderEmbOfFin_mem e.property i)
    have hstep := hS (KGraph.faceTuple e.val e.property i) hXM
      (e.val.orderEmbOfFin e.property i) hzM (deletedVertex_not_mem_face e i) a
    dsimp only [f, a] at hstep
    rw [R.extensionTest_faceTuple] at hstep
    simp only [Function.update_idem] at hstep
    rw [R.average_conditional_zero σ ht e ν i] at hstep
    have hrest (l : Fin k) (hli : l ≠ i) : ν l ≤ j := by
      simpa only [Function.update_of_ne hli] using hzero.1 l
    rw [← R.mixedDensity_replace_round σ ht j S e ν i hi hrest] at hstep
    have hbase := hprior e (he.trans hMQ) (Function.update ν i 0) hzero
    rw [hcount, Nat.cast_add, Nat.cast_one]
    linarith

end SingletonTransfer.ReducedGraph
