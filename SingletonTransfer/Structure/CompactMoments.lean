module

public import Mathlib.Topology.ContinuousMap.StoneWeierstrass
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.MeasureTheory.Integral.BoundedContinuousFunction

/-!
# Mixed moments determine convergence on a finite compact cube

All polynomial tests are handled by their actual monomials. Stone--Weierstrass
and the probability-one uniform integral bound then give convergence against
every bounded continuous function, hence weak convergence of the actual laws.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.CompactMoments

open MeasureTheory Filter
open scoped Topology BigOperators unitInterval

universe u
variable {ι : Type u} [Fintype ι]

abbrev Cube (ι : Type u) := ι → I

def coordinate (i : ι) : C(Cube ι, ℝ) :=
  ⟨fun x => (x i : ℝ), continuous_subtype_val.comp (continuous_apply i)⟩

def polynomial : MvPolynomial ι ℝ →ₐ[ℝ] C(Cube ι, ℝ) :=
  MvPolynomial.aeval coordinate

theorem polynomial_monomial (d : ι →₀ ℕ) (a : ℝ) (x : Cube ι) :
    polynomial (MvPolynomial.monomial d a) x = a * ∏ i, (x i : ℝ) ^ d i := by
  rw [polynomial, MvPolynomial.aeval_monomial,
    Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp [coordinate]

omit [Fintype ι] in
theorem polynomial_separatesPoints : (polynomial (ι := ι)).range.SeparatesPoints := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxy
  refine ⟨coordinate i, ⟨coordinate i, ⟨MvPolynomial.X i, ?_⟩, rfl⟩, ?_⟩
  · exact MvPolynomial.aeval_X coordinate i
  · exact fun h => hi (Subtype.ext h)

theorem integrable_continuousMap (μ : ProbabilityMeasure (Cube ι))
    (f : C(Cube ι, ℝ)) : Integrable f (μ : Measure (Cube ι)) :=
  (BoundedContinuousFunction.mkOfCompact f).integrable (μ : Measure (Cube ι))

theorem dist_integral_le_norm (μ : ProbabilityMeasure (Cube ι)) (f g : C(Cube ι, ℝ)) :
    dist (∫ x, f x ∂(μ : Measure (Cube ι))) (∫ x, g x ∂(μ : Measure (Cube ι))) ≤ ‖f - g‖ := by
  rw [dist_eq_norm, ← integral_sub (integrable_continuousMap μ f) (integrable_continuousMap μ g)]
  exact (BoundedContinuousFunction.mkOfCompact (f - g)).norm_integral_le_norm (μ : Measure (Cube ι))

theorem tendsto_integral_polynomial
    {μn : ℕ → ProbabilityMeasure (Cube ι)} {μ : ProbabilityMeasure (Cube ι)}
    (hmom : ∀ d : ι → ℕ, Tendsto (fun j => ∫ x, ∏ i, (x i : ℝ) ^ d i ∂(μn j : Measure (Cube ι)))
      atTop (nhds (∫ x, ∏ i, (x i : ℝ) ^ d i ∂(μ : Measure (Cube ι)))))
    (p : MvPolynomial ι ℝ) :
    Tendsto (fun j => ∫ x, polynomial p x ∂(μn j : Measure (Cube ι)))
      atTop (nhds (∫ x, polynomial p x ∂(μ : Measure (Cube ι)))) := by
  induction p using MvPolynomial.induction_on' with
  | monomial d a =>
      simpa only [polynomial_monomial, integral_const_mul] using (hmom d).const_mul a
  | add p q hp hq =>
      have hadd (ν : ProbabilityMeasure (Cube ι)) :
          (∫ x, polynomial (p + q) x ∂(ν : Measure (Cube ι))) =
            (∫ x, polynomial p x ∂(ν : Measure (Cube ι))) + (∫ x, polynomial q x ∂(ν : Measure (Cube ι))) := by
        simp only [map_add, ContinuousMap.add_apply]
        exact integral_add (integrable_continuousMap ν _) (integrable_continuousMap ν _)
      simp only [hadd]
      exact hp.add hq

theorem tendsto_integral_continuousMap
    {μn : ℕ → ProbabilityMeasure (Cube ι)} {μ : ProbabilityMeasure (Cube ι)}
    (hmom : ∀ d : ι → ℕ, Tendsto (fun j => ∫ x, ∏ i, (x i : ℝ) ^ d i ∂(μn j : Measure (Cube ι)))
      atTop (nhds (∫ x, ∏ i, (x i : ℝ) ^ d i ∂(μ : Measure (Cube ι)))))
    (f : C(Cube ι, ℝ)) :
    Tendsto (fun j => ∫ x, f x ∂(μn j : Measure (Cube ι))) atTop (nhds (∫ x, f x ∂(μ : Measure (Cube ι)))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨g, hg⟩ := ContinuousMap.exists_mem_subalgebra_near_continuousMap_of_separatesPoints
    (polynomial (ι := ι)).range polynomial_separatesPoints f (ε / 3) (by positivity)
  obtain ⟨p, hp⟩ := g.property
  have hpoly := tendsto_integral_polynomial hmom p
  have hnear : ∀ᶠ j in atTop,
      dist (∫ x, (g : C(Cube ι, ℝ)) x ∂(μn j : Measure (Cube ι))) (∫ x, (g : C(Cube ι, ℝ)) x ∂(μ : Measure (Cube ι))) < ε / 3 := by
    rw [← hp]
    exact hpoly.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hnear] with j hj
  have hfirst : dist (∫ x, f x ∂(μn j : Measure (Cube ι))) (∫ x, (g : C(Cube ι, ℝ)) x ∂(μn j : Measure (Cube ι))) < ε / 3 :=
    (dist_integral_le_norm (μn j) f g).trans_lt (by simpa only [norm_sub_rev] using hg)
  have hlast := (dist_integral_le_norm μ g f).trans_lt hg
  have htri := dist_triangle (∫ x, f x ∂(μn j : Measure (Cube ι)))
    (∫ x, (g : C(Cube ι, ℝ)) x ∂(μn j : Measure (Cube ι))) (∫ x, f x ∂(μ : Measure (Cube ι)))
  have htri' := dist_triangle (∫ x, (g : C(Cube ι, ℝ)) x ∂(μn j : Measure (Cube ι)))
    (∫ x, (g : C(Cube ι, ℝ)) x ∂(μ : Measure (Cube ι))) (∫ x, f x ∂(μ : Measure (Cube ι)))
  linarith

/-- Convergence of every mixed moment gives weak convergence of the joint laws. -/
theorem tendsto_of_moments
    {μn : ℕ → ProbabilityMeasure (Cube ι)} {μ : ProbabilityMeasure (Cube ι)}
    (hmom : ∀ d : ι → ℕ, Tendsto (fun j => ∫ x, ∏ i, (x i : ℝ) ^ d i ∂(μn j : Measure (Cube ι)))
      atTop (nhds (∫ x, ∏ i, (x i : ℝ) ^ d i ∂(μ : Measure (Cube ι))))) :
    Tendsto μn atTop (nhds μ) := by
  apply ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr
  intro f
  exact tendsto_integral_continuousMap hmom f.toContinuousMap

end SingletonTransfer.Structure.CompactMoments
