module

public import SingletonTransfer.Structure.Hypergraphon
public import SingletonTransfer.Structure.ExchangeableArrayIndices

/-!
# Actual finite graph events in Boolean face arrays

The event that every edge of a specified finite hypergraph has color true
is a measurable event of the actual array.  Its finite product indicator is
exactly the ordinary set indicator, including for graphs with no edges.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory Set
open scoped BigOperators

variable {k : ℕ} {V : Type*}

/-- Every actual edge of `G` has Boolean color true in the array. -/
def allEdgesTrue (G : KGraph k V) : Set (Array k V Bool) :=
  {x | ∀ e : G.edges, x ⟨e.val, (G.uniform e.val e.property).le⟩ = true}

theorem measurableSet_allEdgesTrue (G : KGraph k V) : MeasurableSet (allEdgesTrue G) := by
  simp only [allEdgesTrue, Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro e
  exact (MeasurableSet.singleton true).preimage
    (measurable_pi_apply (⟨e.val, (G.uniform e.val e.property).le⟩ : Face k V))

/-- The product of the actual Boolean indicators at the edges of `G`. -/
def allEdgesIndicator (G : KGraph k V) (x : Array k V Bool) : ℝ :=
  ∏ e : G.edges, if x ⟨e.val, (G.uniform e.val e.property).le⟩ = true then 1 else 0

/-- The finite product is precisely the indicator of the all-edges event. -/
theorem allEdgesIndicator_eq_indicator (G : KGraph k V) (x : Array k V Bool) :
    allEdgesIndicator G x = (allEdgesTrue G).indicator (fun _ => (1 : ℝ)) x := by
  classical
  by_cases hx : x ∈ allEdgesTrue G
  · rw [Set.indicator_of_mem hx]
    exact Finset.prod_eq_one fun e _ => ite_eq_left (hx e)
  · rw [Set.indicator_of_notMem hx]
    obtain ⟨e, he⟩ : ∃ e : G.edges,
        x ⟨e.val, (G.uniform e.val e.property).le⟩ ≠ true := by
      simpa only [allEdgesTrue, mem_ofPred_eq, not_forall] using hx
    exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right he)

theorem measurable_allEdgesIndicator (G : KGraph k V) : Measurable (allEdgesIndicator G) := by
  have he : allEdgesIndicator G = (allEdgesTrue G).indicator (fun _ => (1 : ℝ)) :=
    funext (allEdgesIndicator_eq_indicator G)
  rw [he]
  exact measurable_const.indicator (measurableSet_allEdgesTrue G)

theorem allEdgesIndicator_nonneg (G : KGraph k V) (x : Array k V Bool) :
    0 ≤ allEdgesIndicator G x := by
  rw [allEdgesIndicator_eq_indicator]
  exact Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem allEdgesIndicator_le_one (G : KGraph k V) (x : Array k V Bool) :
    allEdgesIndicator G x ≤ 1 := by
  rw [allEdgesIndicator_eq_indicator]
  by_cases hx : x ∈ allEdgesTrue G
  · simp only [Set.indicator_of_mem hx, le_refl]
  · simp only [Set.indicator_of_notMem hx, zero_le_one]

theorem allEdgesIndicator_range (G : KGraph k V) (x : Array k V Bool) :
    0 ≤ allEdgesIndicator G x ∧ allEdgesIndicator G x ≤ 1 :=
  ⟨allEdgesIndicator_nonneg G x, allEdgesIndicator_le_one G x⟩

/-- The actual all-edges indicator is integrable under every finite law. -/
theorem integrable_allEdgesIndicator (G : KGraph k V) (μ : Measure (Array k V Bool))
    [IsFiniteMeasure μ] : Integrable (allEdgesIndicator G) μ := by
  have he : allEdgesIndicator G = (allEdgesTrue G).indicator (fun _ => (1 : ℝ)) :=
    funext (allEdgesIndicator_eq_indicator G)
  rw [he]
  exact (integrable_const (1 : ℝ)).indicator (measurableSet_allEdgesTrue G)

/-- Its integral is exactly the real mass of the actual graph event. -/
theorem integral_allEdgesIndicator (G : KGraph k V) (μ : Measure (Array k V Bool)) :
    (∫ x, allEdgesIndicator G x ∂μ) = (μ (allEdgesTrue G)).toReal := by
  simp_rw [allEdgesIndicator_eq_indicator]
  exact integral_indicator_one (measurableSet_allEdgesTrue G)

end SingletonTransfer.Structure.ExchangeableArray
