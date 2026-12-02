module

public import SingletonTransfer.Weighted.CoordinateSampling

/-!
# Exact cardinalities of uniformly weighted coordinate sections

Fixing one coordinate leaves the uniform distribution on the actual product
of the other coordinate classes. The resulting degree is the cardinality of
the allowed section divided by that product's size.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Reduced.Sampling

universe u v

variable {ι : Type u} {X : ι → Type v}
  [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)]

attribute [local instance] Classical.propDecidable

/-- Exact uniform conditional density, with the prescribed coordinate
removed from the denominator. -/
theorem coordinateMean_uniform_indicator [∀ i, Nonempty (X i)]
    (D : Finset (∀ i, X i)) (i : ι) (a : X i) :
    coordinateMean (fun j => uniformWeight (X j)) (indicator D) i a =
      ((D.filter fun x => x i = a).card : ℝ) /
        (Fintype.card (∀ j : {j : ι // j ≠ i}, X j) : ℝ) := by
  let encode := fun z : (∀ j : {j : ι // j ≠ i}, X j) =>
    (Equiv.piSplitAt i X).symm (a, z)
  have hinj : Function.Injective encode := by
    intro z z' h
    have h' := (Equiv.piSplitAt i X).symm.injective h
    exact Prod.mk.inj h' |>.2
  let S : Finset (∀ j : {j : ι // j ≠ i}, X j) :=
    Finset.univ.filter fun z => encode z ∈ D
  have himage : S.image encode = D.filter (fun x => x i = a) := by
    ext x
    constructor
    · rintro hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      refine Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hz).2, ?_⟩
      simp only [encode, Equiv.piSplitAt_symm_apply, dite_true]
    · intro hx
      obtain ⟨hxD, hxi⟩ := Finset.mem_filter.mp hx
      refine Finset.mem_image.mpr ⟨(Equiv.piSplitAt i X x).2, ?_, ?_⟩
      · apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        have hfirst : (Equiv.piSplitAt i X x).1 = a := hxi
        have he : (a, (Equiv.piSplitAt i X x).2) = Equiv.piSplitAt i X x := by
          rw [← hfirst]
        simpa only [encode, he, Equiv.symm_apply_apply] using hxD
      · have hfirst : (Equiv.piSplitAt i X x).1 = a := hxi
        have he : (a, (Equiv.piSplitAt i X x).2) = Equiv.piSplitAt i X x := by
          rw [← hfirst]
        simp only [encode, he, Equiv.symm_apply_apply]
  have hcard : S.card = (D.filter fun x => x i = a).card := by
    rw [← himage, Finset.card_image_of_injective _ hinj]
  rw [coordinateMean_eq_split (fun _ => isProbabilityWeight_uniformWeight),
    mean_pi_uniform_eq_average]
  have hind : (fun z => indicator D ((Equiv.piSplitAt i X).symm (a, z))) =
      indicator S := by
    funext z
    simp only [indicator, S, Finset.mem_filter, Finset.mem_univ, true_and, encode]
    congr 2
  rw [hind, average_eq_mean, mean_indicator]
  simp only [mass, uniformWeight, Finset.sum_const, nsmul_eq_mul, mul_one_div, hcard]

end SingletonTransfer.WeightedKernel
