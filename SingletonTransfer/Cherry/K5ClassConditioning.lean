module

public import SingletonTransfer.Cherry.K5ConditionalAveraging

/-! Exact normalized laws on the two actual colour classes. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.K5Averaging

open Finset WeightedKernel Palette
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {X : Type u} [Fintype X]

omit [Fintype X] in
theorem event_normalizedRestriction (μ : X → ℝ) (C : Finset X) (Q : X → Prop) :
    event (normalizedRestriction μ C) (fun x => Q x.val) =
      mass μ (C.filter Q) / mass μ C := by
  rw [event, mean]
  calc
    _ = (∑ x : C, if Q x.val then μ x.val else 0) / mass μ C := by
      rw [div_eq_mul_inv, sum_mul]
      apply sum_congr rfl
      intro x _
      by_cases hx : Q x.val <;> simp only [hx, ite_true, ite_false,
        normalizedRestriction, mul_one, mul_zero, zero_mul, div_eq_mul_inv]
    _ = _ := by
      rw [sum_coe_sort C (fun x => if Q x then μ x else 0)]
      simp only [mass, sum_filter]

def colourClass (colour : X → Bool) (c : Bool) : Finset X :=
  univ.filter (fun x => colour x = c)

abbrev ColourPoints (colour : X → Bool) (c : Bool) := colourClass colour c

theorem colourPoints_value {colour : X → Bool} {c : Bool} (x : ColourPoints colour c) :
    colour x.val = c := (mem_filter.mp x.property).2

def colourLaw (μ : X → ℝ) (colour : X → Bool) (c : Bool) : ColourPoints colour c → ℝ :=
  normalizedRestriction μ (colourClass colour c)

theorem mass_colourClass (μ : X → ℝ) (colour : X → Bool) (c : Bool) :
    mass μ (colourClass colour c) = event μ (fun x => colour x = c) := by
  rw [event_eq_mass]
  congr 1
  ext x
  simp only [colourClass, mem_filter, mem_univ, true_and]

theorem colourLaw_probability {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (colour : X → Bool) (c : Bool) (hc : 0 < event μ (fun x => colour x = c)) :
    IsProbabilityWeight (colourLaw μ colour c) := by
  apply isProbabilityWeight_normalizedRestriction hμ
  rw [mass_colourClass]
  exact hc

theorem event_colourLaw (μ : X → ℝ) (colour : X → Bool) (c : Bool) (Q : X → Prop) :
    event (colourLaw μ colour c) (fun x => Q x.val) =
      event μ (fun x => colour x = c ∧ Q x) / event μ (fun x => colour x = c) := by
  rw [colourLaw, event_normalizedRestriction, mass_colourClass]
  congr 1
  rw [event_eq_mass]
  congr 1
  ext x
  simp only [colourClass, mem_filter, mem_univ, true_and]

theorem event_colourLaw_lower {μ : X → ℝ} (colour : X → Bool) (c : Bool)
    (Q : X → Prop) {d U : ℝ} (hd : 0 ≤ d)
    (hc : 0 < event μ (fun x => colour x = c))
    (hU : event μ (fun x => colour x = c) ≤ U)
    (hQ : ∀ x, Q x → colour x = c) (hdegree : d ≤ event μ Q) :
    d/U ≤ event (colourLaw μ colour c) (fun x => Q x.val) := by
  have hUpos : 0 < U := hc.trans_le hU
  rw [event_colourLaw]
  have he := event_congr μ (P := fun x => colour x = c ∧ Q x) (Q := Q)
    (fun x => ⟨And.right, fun hx => ⟨hQ x hx, hx⟩⟩)
  rw [he]
  apply (le_div_iff₀ hc).mpr
  have hprod := mul_le_mul_of_nonneg_left hU (div_nonneg hd hUpos.le)
  rw [div_mul_cancel₀ _ hUpos.ne'] at hprod
  exact hprod.trans hdegree

end SingletonTransfer.Cherry.K5Averaging
