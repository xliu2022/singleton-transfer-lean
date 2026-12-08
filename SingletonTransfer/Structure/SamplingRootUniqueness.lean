module

public import SingletonTransfer.Structure.SamplingJoinRepresentation
public import SingletonTransfer.Structure.ZeroKernelClassPermutation

/-! # Canonicality of the root regions in genuine measurable join partitions -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Set

universe u
variable {n q : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

/-- Vanishing of the actual edge kernel whenever its first two vertices
lie in a region forces the actual pair-completion kernel to vanish there. -/
theorem ae_pairKernel_zero_of_value_zero
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : Set Ω)
    (hzero : ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      x.1 0 ∈ B → x.1 1 ∈ B → W.value x = 0) :
    ∀ᵐ x ∂μ, ∀ᵐ y ∂μ, x ∈ B → y ∈ B → W.pairKernel μ x y = 0 := by
  have h := (measurePreserving_pairSplitEquiv (n := n+1) μ).symm.quasiMeasurePreserving.ae hzero
  simp only [pairSplitEquiv_symm_apply, pairCoordinates, Fin.cons_zero, Fin.cons_one] at h
  have hpair := Measure.ae_ae_of_ae_prod h
  have hK : ∀ᵐ p : Ω × Ω ∂μ.prod μ,
      p.1 ∈ B → p.2 ∈ B → W.pairKernel μ p.1 p.2 = 0 := by
    filter_upwards [hpair] with p hp
    intro hx hy
    exact integral_eq_zero_of_ae (hp.mono (fun _ hh => hh hx hy))
  exact Measure.ae_ae_of_ae_prod hK

/-- Any second genuine join partition, with the same positive root masses,
agrees with the recovered zero classes up to permutation and null sets.
The zero-square property of the second partition is derived from its actual
edge rule, rather than supplied as a pair-kernel hypothesis. -/
theorem rootClasses_unique_of_join_rule
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (A B : Fin q → Set Ω)
    (hAdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hArel : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    {w : ℝ} (hw : 0 < w) (hAmass : ∀ i, μ.real (A i) = w)
    (hBmeas : ∀ i, MeasurableSet (B i))
    (hBdisj : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hBmass : ∀ i, μ.real (B i) = w)
    (hrule : ∀ᵐ x : Coordinates (n+3) (Fin (n+3)) Ω ∂coordinateMeasure μ,
      W.value x = if HasZeroClass B x.1 then
        (if DistinctZeroClasses B x.1 then 1 else 0) else W.value x) :
    ∃ e : Equiv.Perm (Fin q), ∀ i, B i =ᵐ[μ] A (e i) := by
  apply ZeroKernel.exists_perm_zeroClasses_ae_eq μ (W.pairKernel μ) A B
    hAdisj hArel hw hAmass hBmeas hBdisj hBmass
  intro i
  apply W.ae_pairKernel_zero_of_value_zero μ (B i)
  filter_upwards [hrule] with x hx
  intro h0 h1
  have hhas : HasZeroClass B x.1 := ⟨0, i, h0⟩
  have hrep : ¬DistinctZeroClasses B x.1 := by
    intro hd
    have hh : (0 : Fin (n+3)) = 1 := hd 0 1 i h0 h1
    have := congrArg Fin.val hh
    simp at this
  simpa only [ite_eq_left hhas, ite_eq_right hrep] using hx

end SingletonTransfer.Structure.Hypergraphon
