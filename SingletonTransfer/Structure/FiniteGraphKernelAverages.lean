module

public import SingletonTransfer.Structure.FiniteGraphKernelPairs
public import SingletonTransfer.Structure.StationarityKernel

/-! # Exact finite averages for the atomic finite-graph kernel -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory KGraph Hypergraphon WeightedKernel
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {k m N : ℕ}

theorem finiteGraphTemplate_integral (G : KGraph k (Fin N)) (hN : 0 < N)
    (f : Fin N → ℝ) :
    (∫ x, f x ∂(finiteGraphTemplate G hN).measure) = (∑ x, f x) / (N : ℝ) := by
  have he : ∀ (T : FiniteWeightedTemplate k) (f : Fin T.classCount → ℝ),
      (∫ x, f x ∂T.measure) = ∑ x, T.weight x * f x := by
    intro T f
    rw [integral_fintype Integrable.of_finite]
    apply Finset.sum_congr rfl
    intro x _
    simp only [measureReal_def, T.measure_singleton,
      ENNReal.toReal_ofReal (T.positive x).le, smul_eq_mul]
  refine (he (finiteGraphTemplate G hN) f).trans ?_
  change (∑ x : Fin N, uniformFinWeight N x * f x) = _
  simp only [uniformFinWeight, ← Finset.mul_sum]
  ring

theorem finiteGraphTemplate_integral_prod (G : KGraph k (Fin N)) (hN : 0 < N)
    (f : Fin N × Fin N → ℝ) :
    (∫ p, f p ∂(finiteGraphTemplate G hN).measure.prod (finiteGraphTemplate G hN).measure) =
      (∑ x, ∑ y, f (x,y)) / (N : ℝ)^2 := by
  have hp := integral_prod f (μ := (finiteGraphTemplate G hN).measure)
    (ν := (finiteGraphTemplate G hN).measure) Integrable.of_finite
  refine hp.trans ?_
  have hi (x : Fin N) := finiteGraphTemplate_integral G hN (fun y => f (x,y))
  have ho := finiteGraphTemplate_integral G hN
    (fun x => ∫ y, f (x,y) ∂(finiteGraphTemplate G hN).measure)
  refine ho.trans ?_
  change (∑ x : Fin N, ∫ y : Fin N, f (x,y) ∂(finiteGraphTemplate G hN).measure) / (N : ℝ) = _
  calc
    _ = (∑ x : Fin N, (∑ y, f (x,y)) / (N : ℝ)) / (N : ℝ) := by
      congr 1
      exact Finset.sum_congr rfl (fun x _ => hi x)
    _ = _ := by
      rw [← Finset.sum_div]
      ring

theorem finiteGraphTemplate_rowDensity (G : KGraph (m+2) (Fin N)) (hN : 0 < N)
    (x : Fin N) :
    (finiteGraphTemplate G hN).kernel.rowDensity (finiteGraphTemplate G hN).measure x =
      (∑ y, G.normalizedPairDegree x y) / (N : ℝ) := by
  change (∫ y : Fin N, (finiteGraphTemplate G hN).kernel.pairKernel
    (finiteGraphTemplate G hN).measure x y ∂(finiteGraphTemplate G hN).measure) = _
  have he : (fun y : Fin N => (finiteGraphTemplate G hN).kernel.pairKernel
      (finiteGraphTemplate G hN).measure x y) = G.normalizedPairDegree x :=
    funext (finiteGraphTemplate_pairKernel G hN x)
  rw [he]
  exact finiteGraphTemplate_integral G hN _

/-- Actual hom-freeness of the original finite graph gives the genuine
kernel's zero homomorphism density, for any finite source type. -/
theorem finiteGraphTemplate_homDensity_zero {U : Type u} [Fintype U] [DecidableEq U]
    (G : KGraph k (Fin N)) (hN : 0 < N) (A : KGraph k U)
    (h : ¬ Nonempty (KGraph.Hom A G)) :
    (finiteGraphTemplate G hN).kernel.homDensity (finiteGraphTemplate G hN).measure A = 0 := by
  have he : Palette.homFunctions A.toPalette G.toPalette = ∅ := by
    apply Finset.eq_empty_of_forall_notMem
    intro f hf
    exact h ⟨KGraph.Hom.ofPalette ⟨f, Palette.mem_homFunctions.mp hf⟩⟩
  refine ((finiteGraphTemplate G hN).kernel_homDensity A).trans ?_
  change Palette.homDensity A.toPalette G.toPalette (uniformFinWeight N) = 0
  simp only [Palette.homDensity, mass, he, Finset.sum_empty]

end SingletonTransfer.Structure
