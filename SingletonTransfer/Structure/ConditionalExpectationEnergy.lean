module

public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondexpL2
public import Mathlib.Tactic

/-!
# Energy comparison for genuine conditional expectations

Nested orthogonal projections satisfy an exact Pythagorean identity.  In
particular, equal energies force equal projections.  These facts are
specialized below to mathlib's actual `condExpL2` construction.

The dense-test criteria extend an inner-product bound from a dense set, or
from a directed family of subspaces, before applying the projection energy
identity.  Density is an explicit hypothesis here; no representation theorem
or density assertion about coordinate sigma-algebras is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Filter MeasureTheory Set
open scoped Topology ENNReal

section Projections

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E]
  {K L : Submodule 𝕜 E} [K.HasOrthogonalProjection] [L.HasOrthogonalProjection]

/-- The extra energy of projection onto a larger subspace is exactly the
squared distance between the two projections. -/
theorem projection_energy_identity_of_le (hKL : K ≤ L) (x : E) :
    ‖L.starProjection x‖ ^ 2 = ‖K.starProjection x‖ ^ 2 +
      ‖L.starProjection x - K.starProjection x‖ ^ 2 := by
  have ht : K.starProjection (L.starProjection x) = K.starProjection x := by
    exact congrArg (fun z : K => (z : E))
      (Submodule.orthogonalProjectionOnto_starProjection_of_le hKL x)
  simpa only [Submodule.starProjection_orthogonal_val, ht] using
    Submodule.norm_sq_eq_add_norm_sq_starProjection (L.starProjection x) K

/-- A subtractive form of the nested-projection energy identity. -/
theorem projection_energy_difference_of_le (hKL : K ≤ L) (x : E) :
    ‖L.starProjection x - K.starProjection x‖ ^ 2 =
      ‖L.starProjection x‖ ^ 2 - ‖K.starProjection x‖ ^ 2 := by
  linarith [projection_energy_identity_of_le hKL x]

/-- Projection energy is monotone under inclusion of subspaces. -/
theorem projection_energy_mono (hKL : K ≤ L) (x : E) :
    ‖K.starProjection x‖ ^ 2 ≤ ‖L.starProjection x‖ ^ 2 := by
  linarith [projection_energy_identity_of_le hKL x,
    sq_nonneg ‖L.starProjection x - K.starProjection x‖]

/-- For nested subspaces, a reverse energy inequality already forces equality
of the actual projected vectors. -/
theorem projection_eq_of_energy_le_of_le (hKL : K ≤ L) (x : E)
    (henergy : ‖L.starProjection x‖ ^ 2 ≤ ‖K.starProjection x‖ ^ 2) :
    L.starProjection x = K.starProjection x := by
  have hz : ‖L.starProjection x - K.starProjection x‖ ^ 2 = 0 := by
    linarith [projection_energy_identity_of_le hKL x,
      sq_nonneg ‖L.starProjection x - K.starProjection x‖]
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hz))

/-- Equal projection norms leave no additional component in the larger
subspace. -/
theorem projection_eq_of_norm_eq_of_le (hKL : K ≤ L) (x : E)
    (hnorm : ‖L.starProjection x‖ = ‖K.starProjection x‖) :
    L.starProjection x = K.starProjection x :=
  projection_eq_of_energy_le_of_le hKL x (by rw [hnorm])

/-- A reverse norm inequality is another convenient equality criterion. -/
theorem projection_eq_of_norm_le_of_le (hKL : K ≤ L) (x : E)
    (hnorm : ‖L.starProjection x‖ ≤ ‖K.starProjection x‖) :
    L.starProjection x = K.starProjection x :=
  projection_eq_of_energy_le_of_le hKL x
    (pow_le_pow_left₀ (norm_nonneg _) hnorm 2)

/-- Testing against vectors of a subspace controls the norm of the genuine
orthogonal projection onto that subspace. -/
theorem projection_norm_le_of_inner_bound (x : E) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ y ∈ L, ‖inner 𝕜 x y‖ ≤ C * ‖y‖) :
    ‖L.starProjection x‖ ≤ C := by
  have henergy : ‖L.starProjection x‖ ^ 2 ≤ C * ‖L.starProjection x‖ := by
    calc
      ‖L.starProjection x‖ ^ 2 =
          RCLike.re (inner 𝕜 x (L.starProjection x)) := by
        rw [← L.inner_starProjection_left_eq_right,
          L.re_inner_starProjection_eq_normSq]
        rfl
      _ ≤ ‖inner 𝕜 x (L.starProjection x)‖ := RCLike.re_le_norm _
      _ ≤ C * ‖L.starProjection x‖ :=
        hbound _ (Submodule.starProjection_apply_mem _ _)
  by_cases hzero : ‖L.starProjection x‖ = 0
  · simpa only [hzero] using hC
  · have hpos : 0 < ‖L.starProjection x‖ :=
      lt_of_le_of_ne (norm_nonneg _) (Ne.symm hzero)
    nlinarith

/-- An inner-product bound on a dense test set suffices to compare a nested
pair of projections.  The test set need not itself be a subspace. -/
theorem projection_eq_of_dense_inner_bound (hKL : K ≤ L) (x : E)
    (D : Set E) (hdense : (L : Set E) ⊆ closure D)
    (hbound : ∀ y ∈ D,
      ‖inner 𝕜 x y‖ ≤ ‖K.starProjection x‖ * ‖y‖) :
    L.starProjection x = K.starProjection x := by
  have hclosed : IsClosed {y : E |
      ‖inner 𝕜 x y‖ ≤ ‖K.starProjection x‖ * ‖y‖} :=
    isClosed_le (by fun_prop) (by fun_prop)
  have hextend : closure D ⊆ {y : E |
      ‖inner 𝕜 x y‖ ≤ ‖K.starProjection x‖ * ‖y‖} :=
    closure_minimal hbound hclosed
  apply projection_eq_of_norm_le_of_le hKL x
  exact projection_norm_le_of_inner_bound x (norm_nonneg _)
    (fun y hy => hextend (hdense hy))

/-- The bound needed by the dense-test criterion follows from moving each
test vector into the smaller subspace without changing its norm or its
inner product with the fixed vector. -/
theorem projection_eq_of_dense_transported_tests (hKL : K ≤ L) (x : E)
    (D : Set E) (hdense : (L : Set E) ⊆ closure D)
    (htransport : ∀ y ∈ D, ∃ z ∈ K,
      ‖z‖ = ‖y‖ ∧ inner 𝕜 x z = inner 𝕜 x y) :
    L.starProjection x = K.starProjection x := by
  apply projection_eq_of_dense_inner_bound hKL x D hdense
  intro y hy
  obtain ⟨z, hz, hnorm, hinner⟩ := htransport y hy
  have hproj : inner 𝕜 x z = inner 𝕜 (K.starProjection x) z := by
    have horth := Submodule.starProjection_inner_eq_zero x z hz
    rwa [inner_sub_left, sub_eq_zero] at horth
  rw [← hinner, hproj, ← hnorm]
  exact norm_inner_le_norm _ _

/-- Directed finite test spaces may be supplied through their closed
supremum; no orthogonal-projection instances on the test spaces are needed. -/
theorem projection_eq_of_directed_dense_inner_bound {ι : Type*} [Nonempty ι]
    (hKL : K ≤ L) (x : E) (U : ι → Submodule 𝕜 E)
    (hU : Directed (· ≤ ·) U)
    (hdense : L ≤ (⨆ i, U i).topologicalClosure)
    (hbound : ∀ i y, y ∈ U i →
      ‖inner 𝕜 x y‖ ≤ ‖K.starProjection x‖ * ‖y‖) :
    L.starProjection x = K.starProjection x := by
  apply projection_eq_of_dense_inner_bound hKL x
    ((⨆ i, U i : Submodule 𝕜 E) : Set E)
  · rw [← Submodule.topologicalClosure_coe]
    exact fun _ hy => hdense hy
  · intro y hy
    obtain ⟨i, hi⟩ := (Submodule.mem_iSup_of_directed U hU).mp hy
    exact hbound i y hi

/-- A dense set of tests can be moved into the smaller subspace by linear
isometries fixing the vector whose conditional expectation is taken. -/
theorem projection_eq_of_dense_isometries (hKL : K ≤ L) (x : E)
    (D : Set E) (hdense : (L : Set E) ⊆ closure D)
    (htransport : ∀ y ∈ D, ∃ T : E →ₗᵢ[𝕜] E,
      T x = x ∧ T y ∈ K) :
    L.starProjection x = K.starProjection x := by
  apply projection_eq_of_dense_transported_tests hKL x D hdense
  intro y hy
  obtain ⟨T, hx, hmem⟩ := htransport y hy
  refine ⟨T y, hmem, T.norm_map y, ?_⟩
  simpa only [hx] using T.inner_map_map x y

end Projections

section DirectedEnergy

variable {𝕜 E ι : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [Preorder ι] [NeBot (atTop : Filter ι)]
  (U : ι → Submodule 𝕜 E) [∀ i, (U i).HasOrthogonalProjection]
  [(⨆ i, U i).topologicalClosure.HasOrthogonalProjection]

/-- A uniform energy bound for an increasing family passes to projection
onto the closure of its supremum. -/
theorem projection_closure_iSup_energy_le (hU : Monotone U) (x : E) {C : ℝ}
    (hbound : ∀ i, ‖(U i).starProjection x‖ ^ 2 ≤ C) :
    ‖(⨆ i, U i).topologicalClosure.starProjection x‖ ^ 2 ≤ C := by
  exact le_of_tendsto
    ((Submodule.starProjection_tendsto_closure_iSup U hU x).norm.pow 2)
    (Eventually.of_forall hbound)

end DirectedEnergy

section ConditionalExpectation

variable {α E 𝕜 : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
  [InnerProductSpace 𝕜 E] [CompleteSpace E]
  {m₁ m₂ m₀ : MeasurableSpace α} {μ : Measure α}

omit [CompleteSpace E] in
/-- Enlarging a sigma-algebra enlarges its actual closed subspace in `L²`. -/
theorem lpMeas_mono_of_le (h12 : m₁ ≤ m₂) :
    lpMeas E 𝕜 m₁ 2 μ ≤ lpMeas E 𝕜 m₂ 2 μ := by
  intro f hf
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    (AEStronglyMeasurable.mono h12
      (mem_lpMeas_iff_aestronglyMeasurable.mp hf))

/-- The exact energy increment for mathlib's `L²` conditional expectations. -/
theorem condExpL2_energy_identity (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (f : Lp E 2 μ) :
    ‖(condExpL2 E 𝕜 h₂ f : Lp E 2 μ)‖ ^ 2 =
      ‖(condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ ^ 2 +
      ‖(condExpL2 E 𝕜 h₂ f : Lp E 2 μ) -
        (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ ^ 2 := by
  let : Fact (m₁ ≤ m₀) := ⟨h12.trans h₂⟩
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  exact projection_energy_identity_of_le (lpMeas_mono_of_le h12) f

/-- The squared `L²` distance between nested conditional expectations is
their energy difference. -/
theorem condExpL2_energy_difference (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (f : Lp E 2 μ) :
    ‖(condExpL2 E 𝕜 h₂ f : Lp E 2 μ) -
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ ^ 2 =
      ‖(condExpL2 E 𝕜 h₂ f : Lp E 2 μ)‖ ^ 2 -
      ‖(condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ ^ 2 := by
  linarith [condExpL2_energy_identity (E := E) (𝕜 := 𝕜) h12 h₂ f]

/-- Equal energies imply equality of the actual `L²` conditional
expectations, viewed in their common ambient `L²` space. -/
theorem condExpL2_eq_of_energy_le (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (f : Lp E 2 μ)
    (henergy : ‖(condExpL2 E 𝕜 h₂ f : Lp E 2 μ)‖ ^ 2 ≤
      ‖(condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ ^ 2) :
    (condExpL2 E 𝕜 h₂ f : Lp E 2 μ) =
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ) := by
  let : Fact (m₁ ≤ m₀) := ⟨h12.trans h₂⟩
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  exact projection_eq_of_energy_le_of_le (lpMeas_mono_of_le h12) f henergy

/-- The norm-equality formulation for actual `L²` conditional expectations. -/
theorem condExpL2_eq_of_norm_eq (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (f : Lp E 2 μ)
    (hnorm : ‖(condExpL2 E 𝕜 h₂ f : Lp E 2 μ)‖ =
      ‖(condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖) :
    (condExpL2 E 𝕜 h₂ f : Lp E 2 μ) =
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ) :=
  condExpL2_eq_of_energy_le h12 h₂ f (by rw [hnorm])

/-- A dense test-set criterion directly for actual `L²` conditional
expectations. -/
theorem condExpL2_eq_of_dense_inner_bound (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀)
    (f : Lp E 2 μ) (D : Set (Lp E 2 μ))
    (hdense : (lpMeas E 𝕜 m₂ 2 μ : Set (Lp E 2 μ)) ⊆ closure D)
    (hbound : ∀ g ∈ D, ‖inner 𝕜 f g‖ ≤
      ‖(condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ * ‖g‖) :
    (condExpL2 E 𝕜 h₂ f : Lp E 2 μ) =
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ) := by
  let : Fact (m₁ ≤ m₀) := ⟨h12.trans h₂⟩
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  exact projection_eq_of_dense_inner_bound (lpMeas_mono_of_le h12) f D hdense hbound

/-- A directed family of finite-coordinate `L²` test spaces can establish
equality of two genuine conditional expectations once its density is known. -/
theorem condExpL2_eq_of_directed_dense_inner_bound {ι : Type*} [Nonempty ι]
    (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (f : Lp E 2 μ)
    (U : ι → Submodule 𝕜 (Lp E 2 μ)) (hU : Directed (· ≤ ·) U)
    (hdense : lpMeas E 𝕜 m₂ 2 μ ≤ (⨆ i, U i).topologicalClosure)
    (hbound : ∀ i g, g ∈ U i → ‖inner 𝕜 f g‖ ≤
      ‖(condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ)‖ * ‖g‖) :
    (condExpL2 E 𝕜 h₂ f : Lp E 2 μ) =
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ) := by
  let : Fact (m₁ ≤ m₀) := ⟨h12.trans h₂⟩
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  exact projection_eq_of_directed_dense_inner_bound
    (lpMeas_mono_of_le h12) f U hU hdense hbound

/-- The norm-and-correlation preservation formulation for `condExpL2`. -/
theorem condExpL2_eq_of_dense_transported_tests
    (h12 : m₁ ≤ m₂) (h₂ : m₂ ≤ m₀) (f : Lp E 2 μ)
    (D : Set (Lp E 2 μ))
    (hdense : (lpMeas E 𝕜 m₂ 2 μ : Set (Lp E 2 μ)) ⊆ closure D)
    (htransport : ∀ g ∈ D, ∃ h ∈ lpMeas E 𝕜 m₁ 2 μ,
      ‖h‖ = ‖g‖ ∧ inner 𝕜 f h = inner 𝕜 f g) :
    (condExpL2 E 𝕜 h₂ f : Lp E 2 μ) =
      (condExpL2 E 𝕜 (h12.trans h₂) f : Lp E 2 μ) := by
  let : Fact (m₁ ≤ m₀) := ⟨h12.trans h₂⟩
  let : Fact (m₂ ≤ m₀) := ⟨h₂⟩
  exact projection_eq_of_dense_transported_tests
    (lpMeas_mono_of_le h12) f D hdense htransport

end ConditionalExpectation

end SingletonTransfer.Structure
