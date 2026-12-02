module

public import SingletonTransfer.Reduced.RoundStep
public import SingletonTransfer.Reduced.Restriction

/-!
# Concatenating the reduced sampling rounds

Distinct round profiles preserve all but half the desired density error.
The proportion of repeated round labels costs at most the remaining half.
Concatenation therefore gives one fixed labelled class size on every retained
constituent, and both sampling and index restriction preserve forbidden copies.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

universe u v w

open scoped BigOperators
open WeightedKernel Reduced.Sampling Reduced.Rounds

variable {k r t m : ℕ} {I : Type u} [LinearOrder I]

attribute [local instance] Classical.propDecidable

/-- Concatenate the first `r` rounds in each original face class. -/
def concatenateRounds (R : ReducedGraph k I) (σ : R.RoundSamples t) (r : ℕ) :
    ∀ X, Fin (r * t) → Fin (R.size X) :=
  fun X => concatenate (fun j : Fin r => σ j.val X)

/-- An entirely sampled profile is the average over its actual positions. -/
theorem mixedDensity_positive_profile (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (e : Face k I) (w : Fin k → Fin r) :
    R.mixedDensity σ e (fun i => (w i).val + 1) =
      average (fun a : Fin k → Fin t => indicator (R.tuples e)
        (fun i => σ (w i).val (KGraph.faceTuple e.val e.property i) (a i))) := by
  change mean (piWeight (fun i => Palette.pushWeight
    (σ (w i).val (KGraph.faceTuple e.val e.property i)) (uniformWeight (Fin t))))
    (indicator (R.tuples e)) = _
  exact mean_pi_push_uniform _ _

/-- The counting density of the concatenated palette is its product sample
average; repeated original vertices retain their labelled multiplicities. -/
theorem concatenated_uniformValue_eq_average (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (r : ℕ) (e : Face k I) :
    ReducedConstituents.uniformValue
      (R.sampledConstituents (R.concatenateRounds σ r) e) =
      average (fun a : Fin k → Fin (r * t) => indicator (R.tuples e)
        (fun i => concatenate (fun j : Fin r =>
          σ j.val (KGraph.faceTuple e.val e.property i)) (a i))) := by
  rw [R.sampled_uniformValue_eq_average (R.concatenateRounds σ r) e]
  congr 1
  funext a
  dsimp only [sampleTuple, concatenateRounds, indicator]
  by_cases h : R.sampleTuple (R.concatenateRounds σ r) e a ∈ R.tuples e
  · have h' : (fun i => concatenate (fun j : Fin r =>
        σ j.val (KGraph.faceTuple e.val e.property i)) (a i)) ∈ R.tuples e := h
    simp only [ite_eq_left h, ite_eq_left h']
  · have h' : (fun i => concatenate (fun j : Fin r =>
        σ j.val (KGraph.faceTuple e.val e.property i)) (a i)) ∉ R.tuples e := h
    simp only [ite_eq_right h, ite_eq_right h']

/-- Density on injective round profiles survives concatenation with only
the collision error. -/
theorem concatenated_uniformValue_lower (R : ReducedGraph k I)
    (σ : R.RoundSamples t) (e : Face k I) (hr : 0 < r)
    {d ε : ℝ} (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2)
    (hprofiles : ∀ w : Fin k → Fin r, Function.Injective w →
      d - ε / 2 ≤ R.mixedDensity σ e (fun i => (w i).val + 1)) :
    d - ε ≤ ReducedConstituents.uniformValue
      (R.sampledConstituents (R.concatenateRounds σ r) e) := by
  rw [concatenated_uniformValue_eq_average]
  apply average_concatenate_ge hr
    (fun i (j : Fin r) => σ j.val (KGraph.faceTuple e.val e.property i))
    (indicator (R.tuples e)) hd hε hcollision
  · intro a
    simp only [indicator]
    split <;> norm_num
  · intro w hw
    rw [← mixedDensity_positive_profile]
    exact hprofiles w hw

/-- The concatenated constituents on a retained set, indexed in increasing
order by all its vertices. -/
def concatenatedConstituents (R : ReducedGraph k I) (σ : R.RoundSamples t)
    (r : ℕ) (M : Finset I) (hM : M.card = m) :
    Face k (Fin m) → Palette k (Fin (r * t)) :=
  fun e => R.sampledConstituents (R.concatenateRounds σ r)
    (Face.map (M.orderEmbOfFin hM).toEmbedding e)

/-- Neither concatenating sample labels nor restricting the indices creates
a new forbidden reduced embedding. -/
theorem FreeFamily.concatenated {ι : Type v} {C : ι → Type w}
    {F : ∀ i, KGraph k (C i)} {R : ReducedGraph k I}
    (hR : FreeFamily F R) (σ : R.RoundSamples t) (hr : 0 < r) (ht : 0 < t)
    (M : Finset I) (hM : M.card = m) :
    FreeFamily F (ofConstituents (R.concatenatedConstituents σ r M hM)
      (Nat.mul_pos hr ht)) :=
  FreeFamily.restrictConstituents _ _
    (hR.sampled (R.concatenateRounds σ r) (Nat.mul_pos hr ht)) (M.orderEmbOfFin hM)

/-- Every injective choice of positive rounds samples exactly `k` coordinates. -/
theorem RoundInvariant.positive_profile_lower
    {R : ReducedGraph k I} {σ : R.RoundSamples t} {d δ : ℝ} {M : Finset I}
    (hR : R.RoundInvariant σ d δ r M) (e : Face k I) (he : e.val ⊆ M)
    (w : Fin k → Fin r) (hw : Function.Injective w) :
    d - δ * (k : ℝ) ≤ R.mixedDensity σ e (fun i => (w i).val + 1) := by
  simpa only [positiveCount_rounds] using
    hR e he (fun i => (w i).val + 1) (admissible_of_injective_rounds w hw)

/-- A per-coordinate loss of `ε/(2k)` and at most `ε/2` round collisions
give the final counting density `d-ε` on every surviving constituent. -/
theorem RoundInvariant.concatenated_uniformValue_lower
    {R : ReducedGraph k I} {σ : R.RoundSamples t} {d ε : ℝ} {M : Finset I}
    (hR : R.RoundInvariant σ d (ε / (2 * (k : ℝ))) r M)
    (hk : 0 < k) (hr : 0 < r) (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2)
    (e : Face k I) (he : e.val ⊆ M) :
    d - ε ≤ ReducedConstituents.uniformValue
      (R.sampledConstituents (R.concatenateRounds σ r) e) := by
  apply R.concatenated_uniformValue_lower σ e hr hd hε hcollision
  intro w hw
  have h := hR.positive_profile_lower e he w hw
  have hloss : ε / (2 * (k : ℝ)) * (k : ℝ) = ε / 2 := by
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
    field_simp [hk0]
  rw [hloss] at h
  exact h

/-- The same bound as an integer tuple count, ready for reduced density. -/
theorem RoundInvariant.concatenated_count_lower
    {R : ReducedGraph k I} {σ : R.RoundSamples t} {d ε : ℝ} {M : Finset I}
    (hR : R.RoundInvariant σ d (ε / (2 * (k : ℝ))) r M)
    (hk : 0 < k) (hr : 0 < r) (ht : 0 < t) (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2)
    (e : Face k I) (he : e.val ⊆ M) :
    (d - ε) * ((r * t : ℕ) : ℝ) ^ k ≤
      ((R.sampledConstituents (R.concatenateRounds σ r) e).tuples.card : ℝ) := by
  have h := hR.concatenated_uniformValue_lower hk hr hd hε hcollision e he
  exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr (Nat.mul_pos hr ht)) k)).mp h

/-- The increasing indexing of the surviving set gives a reduced graph
with the fixed class size `r*t` and the desired uniform density. -/
theorem RoundInvariant.concatenated_uniformDense
    {R : ReducedGraph k I} {σ : R.RoundSamples t} {d ε : ℝ} {M : Finset I}
    (hR : R.RoundInvariant σ d (ε / (2 * (k : ℝ))) r M)
    (hk : 0 < k) (hr : 0 < r) (ht : 0 < t) (hd : d ≤ 1) (hε : 0 ≤ ε)
    (hcollision : (k.choose 2 : ℝ) / r ≤ ε / 2) (hM : M.card = m) :
    (ofConstituents (R.concatenatedConstituents σ r M hM)
      (Nat.mul_pos hr ht)).UniformDense (d - ε) := by
  apply (ofConstituents_uniformDense_iff _ _ _).mpr
  intro e
  apply hR.concatenated_count_lower hk hr ht hd hε hcollision
  intro x hx
  obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hx
  exact M.orderEmbOfFin_mem hM a

end SingletonTransfer.ReducedGraph
