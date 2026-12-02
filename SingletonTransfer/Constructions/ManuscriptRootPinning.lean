module

public import SingletonTransfer.Constructions.ManuscriptRootPinningBudget

/-! The root-forcing lemma with precisely the manuscript's dyadic sample
condition, tolerance, and cardinality bound. -/

@[expose] public section

namespace SingletonTransfer.Palette
open WeightedKernel
universe u v w z
variable {ι : Type w} {W : ι → Type z}
attribute [local instance] Classical.propDecidable

theorem root_pinning_at_manuscript_parameters
    (A : ∀ i, Palette 3 (W i)) (q m : ℕ) {κ : ℝ}
    (hκ : 0 < κ) (hκone : κ ≤ 1) (hm : 3 ≤ m)
    (hsize : 6/(κ^2/16) ≤ (m : ℝ))
    (htail : 3*(m : ℝ)/((2 : ℝ)^⌊(m : ℝ)*(κ^2/16)^2/8⌋₊) <
      1/(8*((q+1 : ℕ) : ℝ)))
    (D : Type u) (V : Type v) [Fintype D] [Fintype V]
    (P : Palette 3 D) (Q : Palette 3 V) (f : Hom P Q) (c : V)
    (ν : D → ℝ) (a : ℝ) (hcap : deficientCoordinateCapacity A ≤ a)
    (ha : a ≤ 1-κ) (hν : IsProbabilityWeight ν)
    (hdata : P.CoordinateDegreeAtLeast ν (a-κ^2/32))
    (hbad : ∀ s : Fin 3, mean (piWeight (fun _ : Fin 2 => ν))
      (fun z => if Fin.insertNth s c ![f (z 0),f (z 1)] ∉ Q.tuples then (1 : ℝ) else 0) ≤
        manuscriptRootPinningTolerance q m) :
    ∃ U : Finset V, U.card ≤ manuscriptRootPinningSize q m ∧ ∃ hc : c ∈ U,
      RootForced A q (Q.induce U) ⟨c,hc⟩ := by
  classical
  obtain ⟨hζ,hcollision,hfailure⟩ := manuscriptRootPinningBudget hκ hm hsize htail
  exact root_pinning_of_prescribed_budget A q m hκ hκone hm hζ.le hcollision hfailure
    D V P Q f c ν a hcap ha hν hdata hbad

end SingletonTransfer.Palette
