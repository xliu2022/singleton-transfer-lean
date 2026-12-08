module

public import SingletonTransfer.Structure.GammaSeed
public import SingletonTransfer.Structure.BoundedColorabilityFamily
public import SingletonTransfer.Structure.InfiniteTemplateStability

/-!
# Actual free finite realizations of the six-vertex extremal seed

Each positive weighting gives canonical finite graphs of every order, each
admitting a homomorphism into the eight-edge template. Their normalized edge
densities tend to `2/9`. A concrete injective sequence of parameters is kept
inside `(0,1/6)` for the subsequent profile separation argument.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.GammaSeed

open KGraph Palette Filter
open scoped Topology

def parameter (n : ℕ) : ℝ := ((n : ℝ) + 12)⁻¹

theorem parameter_pos (n : ℕ) : 0 < parameter n := by
  unfold parameter
  positivity

theorem parameter_lt (n : ℕ) : parameter n < 1 / 6 := by
  rw [parameter, inv_eq_one_div]
  apply (div_lt_iff₀ (show 0 < (n : ℝ) + 12 by positivity)).mpr
  nlinarith only [Nat.cast_nonneg (α := ℝ) n]

theorem parameter_injective : Function.Injective parameter := by
  intro m n h
  have he := congrArg (fun x : ℝ => x⁻¹) h
  simp only [parameter, inv_inv] at he
  exact_mod_cast (add_right_cancel he)

/-- The separating polynomial is injective on the chosen parameter interval. -/
theorem diamondPolynomial_injective {u v : ℝ}
    (hu : u < 1 / 6) (hv : v < 1 / 6)
    (h : 2 * (3 * u ^ 2 - u + 1) / 27 =
      2 * (3 * v ^ 2 - v + 1) / 27) : u = v := by
  have hf : (u - v) * (3 * (u + v) - 1) = 0 := by
    nlinarith only [h]
  rcases mul_eq_zero.mp hf with he | he
  · exact sub_eq_zero.mp he
  · linarith only [hu, hv, he]

def templateSequence (n : ℕ) : FiniteWeightedTemplate 3 :=
  template (parameter n) (parameter_pos n) (parameter_lt n)

/-- Freeness holds at every finite order, through the actual template map. -/
theorem template_realization_homFree {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 6) (n : ℕ) :
    HomFreeFamily (BoundedColorability.family graph)
      ((template u hu hu').realization n) :=
  (template u hu hu').realization_homFreeFamily_of_graph graph rfl
    (BoundedColorability.family graph) (BoundedColorability.template_homFree graph) n

theorem template_profile_edgeTest {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 6) :
    ((template u hu hu').profile (edgeTest 3) : ℝ) = 2 / 9 := by
  change homDensity (edgeGraph 3).toPalette graph.toPalette (weight u) = _
  rw [homDensity_edgeGraph_weighted, weightedValue_weight]

/-- The limit concerns the actual normalized finite edge counts. -/
theorem tendsto_template_realization_uniformValue {u : ℝ}
    (hu : 0 < u) (hu' : u < 1 / 6) :
    Tendsto (fun n => ((template u hu hu').realization n).uniformValue)
      atTop (𝓝 (2 / 9 : ℝ)) := by
  have h := (template u hu hu').tendsto_finiteHomDensity_realization (edgeTest 3)
  simpa only [finiteHomDensity_edgeTest, template_profile_edgeTest] using h

theorem templateSequence_realization_homFree (i n : ℕ) :
    HomFreeFamily (BoundedColorability.family graph)
      ((templateSequence i).realization n) :=
  template_realization_homFree (parameter_pos i) (parameter_lt i) n

end SingletonTransfer.Structure.GammaSeed
