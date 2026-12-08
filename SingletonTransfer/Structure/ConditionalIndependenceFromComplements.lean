module

public import Mathlib.Probability.Independence.Conditional
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Indicator
public import Mathlib.Tactic

/-!
# Conditional independence from conditioning on the other coordinates

Suppose that for each coordinate, conditioning its event indicators on a
common sigma-algebra together with all the other coordinates gives the same
conditional expectation as conditioning on the common sigma-algebra alone.
The tower and pull-out properties imply factorization for every finite
intersection.  On a standard Borel sample space, this is exactly mathlib's
`iCondIndep` and `iCondIndepFun`.

The single-coordinate conditional-expectation identities are explicit
hypotheses here.  No array representation or multivariate independence is
assumed in proving the finite-intersection factorization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal MeasureTheory ProbabilityTheory

section IndicatorStep

variable {Ω : Type*} {B C m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The binary factorization step uses only the conditional expectation of
one event given a sigma-algebra containing the other event. -/
theorem condExp_inter_eq_mul_of_condExp_eq
    (hBC : B ≤ C) (hC : C ≤ m₀) {s t : Set Ω}
    (hs : MeasurableSet s) (ht : MeasurableSet[C] t)
    (hlocal : μ⟦s | C⟧ =ᵐ[μ] μ⟦s | B⟧) :
    μ⟦s ∩ t | B⟧ =ᵐ[μ] μ⟦s | B⟧ * μ⟦t | B⟧ := by
  have hinter : (s ∩ t).indicator (fun _ : Ω => (1 : ℝ)) =
      t.indicator (s.indicator (fun _ : Ω => (1 : ℝ))) := by
    ext ω
    by_cases hωs : ω ∈ s <;> by_cases hωt : ω ∈ t <;> simp [hωs, hωt]
  have hinner : μ⟦s ∩ t | C⟧ =ᵐ[μ] t.indicator (μ⟦s | B⟧) := by
    change μ[(s ∩ t).indicator (fun _ : Ω => (1 : ℝ)) | C] =ᵐ[μ] _
    rw [hinter]
    refine (condExp_indicator ((integrable_const (1 : ℝ)).indicator hs) ht).trans ?_
    filter_upwards [hlocal] with ω hω
    by_cases hωt : ω ∈ t <;> simp [hωt, hω]
  have hmul : t.indicator (μ⟦s | B⟧) =
      μ⟦s | B⟧ * t.indicator (fun _ : Ω => (1 : ℝ)) := by
    ext ω
    by_cases hωt : ω ∈ t <;> simp [hωt]
  have hprod : Integrable (μ⟦s | B⟧ * t.indicator (fun _ : Ω => (1 : ℝ))) μ := by
    rw [← hmul]
    exact integrable_condExp.indicator (hC _ ht)
  calc
    μ⟦s ∩ t | B⟧ =ᵐ[μ] μ[μ⟦s ∩ t | C⟧ | B] :=
      (condExp_condExp_of_le hBC hC).symm
    _ =ᵐ[μ] μ[t.indicator (μ⟦s | B⟧) | B] := condExp_congr_ae hinner
    _ =ᵐ[μ] μ⟦s | B⟧ * μ⟦t | B⟧ := by
      rw [hmul]
      exact condExp_mul_of_stronglyMeasurable_left stronglyMeasurable_condExp hprod
        ((integrable_const (1 : ℝ)).indicator (hC _ ht))

end IndicatorStep

section Families

variable {Ω ι : Type*} {m₀ : MeasurableSpace Ω}
  {μ : Measure Ω} [IsFiniteMeasure μ]

/-- The common information and every coordinate sigma-algebra other than
the specified one. -/
@[instance_reducible]
def coordinateComplementSigma (B : MeasurableSpace Ω)
    (m : ι → MeasurableSpace Ω) (i : ι) : MeasurableSpace Ω :=
  B ⊔ ⨆ j, ⨆ (_ : j ≠ i), m j

theorem le_coordinateComplementSigma (B : MeasurableSpace Ω)
    (m : ι → MeasurableSpace Ω) (i : ι) :
    B ≤ coordinateComplementSigma B m i := le_sup_left

theorem coordinateSigma_le_complement {B : MeasurableSpace Ω}
    {m : ι → MeasurableSpace Ω} {i j : ι} (hji : j ≠ i) :
    m j ≤ coordinateComplementSigma B m i :=
  le_sup_of_le_right (le_iSup_of_le j (le_iSup_of_le hji le_rfl))

theorem coordinateComplementSigma_le {B : MeasurableSpace Ω}
    {m : ι → MeasurableSpace Ω} (hB : B ≤ m₀) (hm : ∀ i, m i ≤ m₀) (i : ι) :
    coordinateComplementSigma B m i ≤ m₀ :=
  sup_le hB (iSup_le fun j => iSup_le fun _ => hm j)

/-- Actual finite-intersection conditional factorization, proved by removing
one coordinate at a time.  It does not require a standard Borel sample space. -/
theorem condExp_biInter_eq_prod_of_complement_conditioning
    (B : MeasurableSpace Ω) (hB : B ≤ m₀)
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (hlocal : ∀ i s, MeasurableSet[m i] s →
      μ⟦s | coordinateComplementSigma B m i⟧ =ᵐ[μ] μ⟦s | B⟧)
    (S : Finset ι) (s : ι → Set Ω)
    (hs : ∀ i ∈ S, MeasurableSet[m i] (s i)) :
    μ⟦⋂ i ∈ S, s i | B⟧ =ᵐ[μ] ∏ i ∈ S, μ⟦s i | B⟧ := by
  classical
  revert hs
  induction S using Finset.induction_on with
  | empty =>
      intro _
      simp [condExp_const hB]
      exact Filter.EventuallyEq.rfl
  | @insert i S hi ih =>
      intro hs
      have hsi : MeasurableSet[m i] (s i) := hs i (Finset.mem_insert_self _ _)
      have hsS : ∀ j ∈ S, MeasurableSet[m j] (s j) :=
        fun j hj => hs j (Finset.mem_insert_of_mem hj)
      have hrest : MeasurableSet[coordinateComplementSigma B m i] (⋂ j ∈ S, s j) := by
        apply MeasurableSet.biInter (Finset.countable_toSet S)
        intro j hj
        have hji : j ≠ i := by
          intro hji
          exact hi (hji ▸ hj)
        exact coordinateSigma_le_complement hji _ (hsS j hj)
      rw [Finset.set_biInter_insert, Finset.prod_insert hi]
      exact (condExp_inter_eq_mul_of_condExp_eq
        (le_coordinateComplementSigma B m i) (coordinateComplementSigma_le hB hm i)
        (hm i _ hsi) hrest (hlocal i (s i) hsi)).trans
        (Filter.EventuallyEq.rfl.mul (ih hsS))

/-- Conditioning each coordinate on all the other coordinates can be
replaced by the common sigma-algebra only if the full family is conditionally
independent.  The conclusion is mathlib's actual `iCondIndep`. -/
theorem iCondIndep_of_complement_conditioning [StandardBorelSpace Ω]
    (B : MeasurableSpace Ω) (hB : B ≤ m₀)
    (m : ι → MeasurableSpace Ω) (hm : ∀ i, m i ≤ m₀)
    (hlocal : ∀ i s, MeasurableSet[m i] s →
      μ⟦s | coordinateComplementSigma B m i⟧ =ᵐ[μ] μ⟦s | B⟧) :
    ProbabilityTheory.iCondIndep B hB m μ := by
  apply (ProbabilityTheory.iCondIndep_iff B hB m hm μ).mpr
  intro S s hs
  exact condExp_biInter_eq_prod_of_complement_conditioning B hB m hm hlocal S s hs

/-- The same criterion for actual measurable random variables, allowing
different measurable codomains for the different coordinates. -/
theorem iCondIndepFun_of_complement_conditioning [StandardBorelSpace Ω]
    {C : ι → Type*} [mC : ∀ i, MeasurableSpace (C i)]
    (B : MeasurableSpace Ω) (hB : B ≤ m₀)
    (X : ∀ i, Ω → C i) (hX : ∀ i, @Measurable Ω (C i) m₀ (mC i) (X i))
    (hlocal : ∀ i (s : Set (C i)), MeasurableSet s →
      μ⟦X i ⁻¹' s | coordinateComplementSigma B
        (fun j => (mC j).comap (X j)) i⟧ =ᵐ[μ] μ⟦X i ⁻¹' s | B⟧) :
    ProbabilityTheory.iCondIndepFun B hB X μ := by
  apply (ProbabilityTheory.iCondIndepFun_iff_iCondIndep B hB mC X μ).mpr
  apply iCondIndep_of_complement_conditioning B hB
    (fun i => (mC i).comap (X i)) (fun i => (hX i).comap_le)
  intro i s hs
  obtain ⟨t, ht, rfl⟩ := hs
  exact hlocal i t ht

end Families

end SingletonTransfer.Structure
