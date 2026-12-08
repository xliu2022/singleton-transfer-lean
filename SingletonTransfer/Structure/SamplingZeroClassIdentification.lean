module

public import SingletonTransfer.Structure.SamplingTransversal
public import SingletonTransfer.Structure.TransversalRootSelection
public import SingletonTransfer.Structure.OptimalMasses

/-!
# Identification of the actual zero classes of an extremal kernel

Finite witnesses are selected from the proved conditional sampling law.
The deterministic root-weight convergence theorem then identifies every
positive zero class; neither finiteness nor its mass is a hypothesis.
-/

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter Set Palette
open scoped Topology unitInterval

universe u v w z
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {J : Type v} [Countable J]
variable {ι : Type w} {C : ι → Type z}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

attribute [local instance] Classical.propDecidable

/-- Claim 3.6, for the actual measurable zero-class decomposition of an
extremal kernel. The argument starts with any countable positive family. -/
theorem zeroClass_masses_eq_of_extremal
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq))
    (A : J → Set Ω) (hA : ∀ i, MeasurableSet (A i)) (hpos : ∀ i, 0 < μ (A i))
    (hdisj : Pairwise (fun i j => Disjoint (A i) (A j)))
    (hzero : ∀ᵐ x ∂μ, ∀ᵐ y ∂μ,
      W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i)
    (hstation : ∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2)
    {center : ℝ} (hc : center ∈ Ioo (0 : ℝ) 1)
    (hslope : phiObjectiveSlope q (n+3) (OrdinaryDensity.density F) center = 0) :
    Nonempty (J ≃ Fin q) ∧ ∀ i, μ.real (A i) = center / q := by
  obtain ⟨S, _, hcover, hS, hmass⟩ := exists_positive_zeroClass_exhaustion μ A
  obtain ⟨M, samples, hroot, hnear⟩ := exists_zeroClassSample_near_extremal F hF q hq W μ hH hext
    A hA hpos hdisj hzero hstation S hS hmass
  let S' : ℕ → Finset J := fun j => S (j+M)
  let N : ℕ → ℕ := fun j => zeroClassResidualCount μ A (j+M)
  let P (j : ℕ) : Palette (n+3) (TransversalVertex (S' j) (N j)) :=
    (W.sampleGraph (samples j)).toPalette
  let weights (j : ℕ) := zeroClassSampleWeight μ A (S' j) (N j)
  have hr (j : ℕ) : ∃ R : Finset (TransversalVertex (S' j) (N j)),
      R.card ≤ q ∧ Deficient (fun i => (F i).toPalette) ((P j).induce Rᶜ) :=
    ((W.sampleGraph (samples j)).toPalette_rainbow.rootClass_iff).mp (hroot j)
  choose R hR hdef using hr
  have hnum := proposition_2_3.{w, z, 0} F hF (by omega) q hq
  have hthreshold : (n+1)*(n+2) < q := by
    simpa only [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega, Nat.mul_comm]
      using hnum.2.1
  have hp (j : ℕ) : (P j).Rainbow := (W.sampleGraph (samples j)).toPalette_rainbow
  have hcapacity (j : ℕ) : lagrangian ((P j).induce (R j)ᶜ) ≤ OrdinaryDensity.density F :=
    (lagrangian_le_ordinaryDeficientCapacity (hdef j) ((hp j).induce _)
      ((W.sampleGraph (samples j)).toPalette_symmetric.induce _)).trans
        (OrdinaryDensity.ordinaryDeficientCapacity_le_density F hF)
  have hw (j : ℕ) : IsProbabilityWeight (weights j) :=
    zeroClassSampleWeight_probability μ A hA hdisj (S' j) (N j) (hS (j+M))
      (zeroClassResidualCount_eq_zero_imp μ A (j+M))
  have hlim : Tendsto (fun j => weightedValue (P j) (weights j)) atTop
      (𝓝 (phi q (n+3) (OrdinaryDensity.density F))) := by
    rw [hext, hnum.2.2.2.2.2.1] at hnear
    exact hnear
  apply near_extremal_transversal_atom_identification hnum.1 hthreshold
    (OrdinaryDensity.density_le_one hF) hc hslope S' N P hp R hR weights hw hcapacity hlim
    (fun i => μ.real (A i)) (fun j => μ.real (zeroClassTruncation A (S' j)))
    (fun j => zeroClassResidualWeight μ A S (j+M))
  · intro i
    exact ENNReal.toReal_pos (ne_of_gt (hpos i)) (measure_ne_top μ (A i))
  · exact hmass.comp (tendsto_add_atTop_nat M)
  · exact fun j => zeroClassResidualWeight_nonneg μ A S (j+M)
  · exact (tendsto_zeroClassResidualWeight μ A S hmass).comp (tendsto_add_atTop_nat M)
  · exact fun _ _ => rfl
  · exact fun _ _ => le_rfl
  · exact fun i => (tendsto_add_atTop_nat M).eventually (hcover i)

end SingletonTransfer.Structure.Hypergraphon
