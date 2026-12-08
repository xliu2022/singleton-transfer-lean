module

public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Tactic

/-!
# Actual measure-preserving pullbacks on Lp and L²

A measurable equivalence preserving the actual measure induces a linear
isometric equivalence by function composition.  Almost-everywhere invariance
of a representative is equivalent to fixing its Lp vector.

Information is transported in the pullback direction: if
`MeasurableSpace.comap T m ≤ n`, an `m`-measurable observation composed with
`T` is `n`-measurable.  This statement also holds for the actual almost
everywhere measurable subspaces `lpMeas`.

The final inequality combines this transport with the genuine `condExpL2`
projection.  No exchangeable-array representation is assumed or asserted.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open MeasureTheory Filter
open scoped ENNReal

section PullbackEquivalence

variable {Ω Ω' E 𝕜 : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {ν : Measure Ω'} {p : ℝ≥0∞} [Fact (1 ≤ p)]

/-- The actual pullback by a measure-preserving measurable equivalence,
with inverse given by composition with its measurable inverse. -/
def measurePreservingLpEquiv (T : Ω ≃ᵐ Ω') (hT : MeasurePreserving T μ ν) :
    Lp E p ν ≃ₗᵢ[𝕜] Lp E p μ where
  toFun := Lp.compMeasurePreserving T hT
  invFun := Lp.compMeasurePreserving T.symm (MeasurePreserving.symm T hT)
  left_inv := by
    intro f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [T.self_comp_symm] using Lp.compMeasurePreserving_id_apply f
  right_inv := by
    intro f
    rw [← Lp.compMeasurePreserving_comp_apply]
    simpa only [T.symm_comp_self] using Lp.compMeasurePreserving_id_apply f
  map_add' := (Lp.compMeasurePreservingₗ 𝕜 T hT).map_add
  map_smul' := (Lp.compMeasurePreservingₗ 𝕜 T hT).map_smul
  norm_map' := fun f => Lp.norm_compMeasurePreserving f hT

@[simp]
theorem measurePreservingLpEquiv_apply (T : Ω ≃ᵐ Ω')
    (hT : MeasurePreserving T μ ν) (f : Lp E p ν) :
    measurePreservingLpEquiv (𝕜 := 𝕜) T hT f =
      Lp.compMeasurePreserving T hT f := rfl

@[simp]
theorem measurePreservingLpEquiv_symm_apply (T : Ω ≃ᵐ Ω')
    (hT : MeasurePreserving T μ ν) (f : Lp E p μ) :
    (measurePreservingLpEquiv (𝕜 := 𝕜) T hT).symm f =
      Lp.compMeasurePreserving T.symm (MeasurePreserving.symm T hT) f := rfl

theorem coeFn_measurePreservingLpEquiv (T : Ω ≃ᵐ Ω')
    (hT : MeasurePreserving T μ ν) (f : Lp E p ν) :
    (measurePreservingLpEquiv (𝕜 := 𝕜) T hT f : Ω → E) =ᵐ[μ] f ∘ T :=
  Lp.coeFn_compMeasurePreserving f hT

end PullbackEquivalence

section FixedVectors

variable {Ω E : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E]
  {μ : Measure Ω} {p : ℝ≥0∞} {T : Ω → Ω}

/-- Fixing an Lp vector is exactly almost-everywhere invariance of its
chosen function representative under the actual transformation. -/
theorem lpPullback_fixed_iff (hT : MeasurePreserving T μ μ) (f : Lp E p μ) :
    Lp.compMeasurePreserving T hT f = f ↔ (f : Ω → E) ∘ T =ᵐ[μ] f := by
  constructor
  · intro h
    exact (Lp.coeFn_compMeasurePreserving f hT).symm.trans (by rw [h])
  · intro h
    exact Lp.ext ((Lp.coeFn_compMeasurePreserving f hT).trans h)

theorem lpPullback_fixed_of_pointwise (hT : MeasurePreserving T μ μ)
    (f : Lp E p μ) (hf : ∀ ω, f (T ω) = f ω) :
    Lp.compMeasurePreserving T hT f = f :=
  (lpPullback_fixed_iff hT f).mpr (Eventually.of_forall hf)

/-- Almost-everywhere invariance of an actual MemLp function fixes the
Lp vector constructed from that function. -/
theorem lpPullback_toLp_fixed_of_ae (hT : MeasurePreserving T μ μ)
    {f : Ω → E} (hf : MemLp f p μ) (hfixed : f ∘ T =ᵐ[μ] f) :
    Lp.compMeasurePreserving T hT (hf.toLp f) = hf.toLp f := by
  apply (lpPullback_fixed_iff hT (hf.toLp f)).mpr
  exact (hT.quasiMeasurePreserving.ae_eq_comp hf.coeFn_toLp).trans
    (hfixed.trans hf.coeFn_toLp.symm)

theorem lpPullback_toLp_fixed_of_pointwise (hT : MeasurePreserving T μ μ)
    {f : Ω → E} (hf : MemLp f p μ) (hfixed : ∀ ω, f (T ω) = f ω) :
    Lp.compMeasurePreserving T hT (hf.toLp f) = hf.toLp f :=
  lpPullback_toLp_fixed_of_ae hT hf (Eventually.of_forall hfixed)

end FixedVectors

section InformationTransport

variable {Ω Ω' E : Type*} {m : MeasurableSpace Ω'} {n : MeasurableSpace Ω}
  [m₀ : MeasurableSpace Ω] [m₀' : MeasurableSpace Ω']
  [NormedAddCommGroup E] {μ : Measure Ω} {ν : Measure Ω'} {T : Ω → Ω'}

/-- Pull back a strongly measurable version and its actual almost-everywhere
agreement.  The sigma-algebra inclusion has the pullback direction. -/
theorem aeStronglyMeasurable_comp_of_comap_le
    {f : Ω' → E}
    (hT : Measure.QuasiMeasurePreserving T μ ν) (hf : AEStronglyMeasurable[m] f ν)
    (hmn : MeasurableSpace.comap T m ≤ n) :
    AEStronglyMeasurable[n] (f ∘ T) μ := by
  refine ⟨hf.mk f ∘ T, ?_, hT.ae_eq_comp hf.ae_eq_mk⟩
  exact hf.stronglyMeasurable_mk.comp_measurable (measurable_iff_comap_le.mpr hmn)

/-- The actual Lp pullback moves the actual `lpMeas m` subspace into
`lpMeas n` whenever `comap T m ≤ n`. -/
theorem lpPullback_mem_lpMeas {𝕜 : Type*} [RCLike 𝕜] [NormedSpace 𝕜 E]
    {p : ℝ≥0∞}
    (hT : MeasurePreserving T μ ν) (f : Lp E p ν)
    (hf : f ∈ lpMeas E 𝕜 m p ν) (hmn : MeasurableSpace.comap T m ≤ n) :
    Lp.compMeasurePreserving T hT f ∈ lpMeas E 𝕜 n p μ := by
  apply mem_lpMeas_iff_aestronglyMeasurable.mpr
  exact (aeStronglyMeasurable_comp_of_comap_le hT.quasiMeasurePreserving
    (mem_lpMeas_iff_aestronglyMeasurable.mp hf) hmn).congr
      (Lp.coeFn_compMeasurePreserving f hT).symm

end InformationTransport

section MeasurableInvariance

variable {Ω E 𝕜 : Type*} {m : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {μ : Measure Ω} {p : ℝ≥0∞} {T : Ω → Ω}

/-- If the transformation fixes each strongly measurable observation of
`m`, it also fixes every actual `lpMeas m` vector, including representatives
that only satisfy measurability almost everywhere. -/
theorem lpPullback_fixed_of_lpMeas_invariant (hT : MeasurePreserving T μ μ)
    (f : Lp E p μ) (hf : f ∈ lpMeas E 𝕜 m p μ)
    (hfixed : ∀ g : Ω → E, StronglyMeasurable[m] g → ∀ ω, g (T ω) = g ω) :
    Lp.compMeasurePreserving T hT f = f := by
  apply (lpPullback_fixed_iff hT f).mpr
  have hfm := mem_lpMeas_iff_aestronglyMeasurable.mp hf
  have hmk : (hfm.mk f) ∘ T =ᵐ[μ] hfm.mk f :=
    Eventually.of_forall (hfixed (hfm.mk f) hfm.stronglyMeasurable_mk)
  exact (hT.quasiMeasurePreserving.ae_eq_comp hfm.ae_eq_mk).trans
    (hmk.trans hfm.ae_eq_mk.symm)

end MeasurableInvariance

section ConditionalExpectationBound

variable {Ω E 𝕜 : Type*} {m n : MeasurableSpace Ω} [m₀ : MeasurableSpace Ω]
  [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {μ : Measure Ω} {T : Ω → Ω}

/-- Moving a test function into the smaller information space by actual
measure-preserving composition, while fixing `x`, bounds its correlation
with `x` by the norm of the genuine small conditional expectation. -/
theorem norm_inner_le_condExpL2_of_pullback
    (hT : MeasurePreserving T μ μ) (hn : n ≤ m₀) (x y : Lp E 2 μ)
    (hx : Lp.compMeasurePreserving T hT x = x)
    (hy : y ∈ lpMeas E 𝕜 m 2 μ) (hmn : MeasurableSpace.comap T m ≤ n) :
    ‖inner 𝕜 x y‖ ≤ ‖(condExpL2 E 𝕜 hn x : Lp E 2 μ)‖ * ‖y‖ := by
  let U := Lp.compMeasurePreservingₗᵢ (E := E) (p := 2) 𝕜 T hT
  have hUy : U y ∈ lpMeas E 𝕜 n 2 μ := lpPullback_mem_lpMeas hT y hy hmn
  have hinner : inner 𝕜 x (U y) = inner 𝕜 x y := by
    have h := U.inner_map_map x y
    change inner 𝕜 (Lp.compMeasurePreserving T hT x) (U y) = inner 𝕜 x y at h
    simpa only [hx] using h
  calc
    ‖inner 𝕜 x y‖ = ‖inner 𝕜 x (U y)‖ := congrArg norm hinner.symm
    _ = ‖inner 𝕜 (condExpL2 E 𝕜 hn x : Lp E 2 μ) (U y)‖ :=
      congrArg norm (inner_condExpL2_eq_inner_fun hn x (U y)
        (mem_lpMeas_iff_aestronglyMeasurable.mp hUy)).symm
    _ ≤ ‖(condExpL2 E 𝕜 hn x : Lp E 2 μ)‖ * ‖U y‖ := norm_inner_le_norm _ _
    _ = _ := by rw [U.norm_map]

theorem norm_inner_le_condExpL2_of_pullback_ae
    (hT : MeasurePreserving T μ μ) (hn : n ≤ m₀) (x y : Lp E 2 μ)
    (hx : (x : Ω → E) ∘ T =ᵐ[μ] x)
    (hy : y ∈ lpMeas E 𝕜 m 2 μ) (hmn : MeasurableSpace.comap T m ≤ n) :
    ‖inner 𝕜 x y‖ ≤ ‖(condExpL2 E 𝕜 hn x : Lp E 2 μ)‖ * ‖y‖ :=
  norm_inner_le_condExpL2_of_pullback hT hn x y
    ((lpPullback_fixed_iff hT x).mpr hx) hy hmn

end ConditionalExpectationBound

end SingletonTransfer.Structure
