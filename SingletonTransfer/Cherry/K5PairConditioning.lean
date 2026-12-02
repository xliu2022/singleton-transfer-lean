module

public import SingletonTransfer.Cherry.K5PairSystem
public import SingletonTransfer.Cherry.K5ClassConditioning

/-! Every monochromatic pair has its entire neighbourhood in the opposite colour class. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open K5Averaging Palette WeightedKernel

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [Fintype X]

theorem Bicoloured.opposite_colour {A : PairSystem I X} {μ : X → ℝ}
    {colour : Colouring I X} (h : A.Bicoloured μ colour)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b x : X} {c t : Bool} (hct : c ≠ t)
    (ha : colour i j a = c) (hb : colour i k b = c)
    (he : A.Edge i j k a b x) : colour j k x = t := by
  have hne : colour j k x ≠ c := by
    intro hx
    exact h.2.2 i j k hij hik hjk a b x he ⟨ha.trans hb.symm, hb.trans hx.symm⟩
  exact (Bool.eq_not_iff.mpr hne).trans (Bool.eq_not_iff.mpr hct.symm).symm

theorem conditioned_edge_last {A : PairSystem I X} {μ : X → ℝ}
    {colour : Colouring I X} (hcolour : A.Bicoloured μ colour)
    {d : ℝ} (hdegree : A.MonochromaticCompletionDense μ colour d) (hd : 0 ≤ d)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : X} {c t : Bool} (hct : c ≠ t)
    (ha : colour i j a = c) (hb : colour i k b = c) {U : ℝ}
    (hU : event μ (fun x => colour j k x = t) ≤ U) :
    d/U ≤ event (colourLaw μ (colour j k) t)
      (fun x => A.Edge i j k a b x.val) := by
  apply event_colourLaw_lower (colour j k) t (fun x => A.Edge i j k a b x) hd
    (hcolour.2.1 j k hjk t) hU
  · intro x hx
    exact hcolour.opposite_colour hij hik hjk hct ha hb hx
  · exact hdegree i j k hij hik hjk a b (ha.trans hb.symm)

theorem conditioned_edge_middle {A : PairSystem I X} {μ : X → ℝ}
    {colour : Colouring I X} (hcolour : A.Bicoloured μ colour)
    {d : ℝ} (hdegree : A.MonochromaticCompletionDense μ colour d) (hd : 0 ≤ d)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : X} {c t : Bool} (hct : c ≠ t)
    (ha : colour i j a = c) (hb : colour j k b = c) {U : ℝ}
    (hU : event μ (fun x => colour i k x = t) ≤ U) :
    d/U ≤ event (colourLaw μ (colour i k) t)
      (fun x => A.Edge i j k a x.val b) := by
  have h := conditioned_edge_last hcolour hdegree hd hij.symm hjk hik hct
    (show colour j i a = c by rw [← hcolour.1 i j a]; exact ha) hb hU
  have he := event_congr (colourLaw μ (colour i k) t)
    (P := fun x => A.Edge j i k a b x.val)
    (Q := fun x => A.Edge i j k a x.val b)
    (fun x => A.swap j i k a b x.val)
  exact h.trans_eq he

theorem conditioned_edge_first {A : PairSystem I X} {μ : X → ℝ}
    {colour : Colouring I X} (hcolour : A.Bicoloured μ colour)
    {d : ℝ} (hdegree : A.MonochromaticCompletionDense μ colour d) (hd : 0 ≤ d)
    {i j k : I} (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    {a b : X} {c t : Bool} (hct : c ≠ t)
    (ha : colour i k a = c) (hb : colour j k b = c) {U : ℝ}
    (hU : event μ (fun x => colour i j x = t) ≤ U) :
    d/U ≤ event (colourLaw μ (colour i j) t)
      (fun x => A.Edge i j k x.val a b) := by
  have h := conditioned_edge_last hcolour hdegree hd hik.symm hjk.symm hij hct
    (show colour k i a = c by rw [← hcolour.1 i k a]; exact ha)
    (show colour k j b = c by rw [← hcolour.1 j k b]; exact hb) hU
  have he := event_congr (colourLaw μ (colour i j) t)
    (P := fun x => A.Edge k i j a b x.val)
    (Q := fun x => A.Edge i j k x.val a b)
    (fun x => A.cycle k i j a b x.val)
  exact h.trans_eq he

end SingletonTransfer.Cherry.PairSystem
