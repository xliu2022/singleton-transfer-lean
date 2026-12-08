module

public import SingletonTransfer.Structure.ExchangeableArrayAnchorLocality
public import SingletonTransfer.Structure.FiniteKernelSymmetrization

/-!
# One everywhere symmetric sampler for all actual top-face anchors

Inverse pullback defines the genuine left action of finite vertex
permutations on the common lower-observation space. Averaging the canonical
anchored kernel along this finite action produces an everywhere invariant
Markov kernel. The proved exchangeable-array symmetry shows that averaging
preserves its conditional laws almost everywhere for every anchor.

The universal measure-determined sampler gives one jointly measurable
function, pointwise invariant under every finite relabeling. Its law agrees
with the actual top conditional distribution given the full lower array.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory Function
open scoped unitInterval

variable {k : ℕ} {A C : Type*}

/-- Inverse pullback is a left action; ordinary pullback has reversed composition. -/
@[instance_reducible]
def inverseRelabelMulAction (r : ℕ) (V D : Type*) [DecidableEq V] :
    MulAction (Equiv.Perm V) (Array r V D) where
  smul τ x := relabel τ.symm.toEmbedding x
  one_smul x := relabel_refl x
  mul_smul p q x := relabel_comp p.symm.toEmbedding q.symm.toEmbedding x

local instance anchorInputAction :
    MulAction (Equiv.Perm (Fin (k + 1))) (Array k (Fin (k + 1)) (Finset A → C)) :=
  inverseRelabelMulAction k (Fin (k + 1)) (Finset A → C)

theorem measurable_anchorInputAction [MeasurableSpace C]
    (τ : Equiv.Perm (Fin (k + 1))) :
    Measurable (fun y : Array k (Fin (k + 1)) (Finset A → C) => τ • y) :=
  measurable_relabel τ.symm.toEmbedding

section Kernels

variable [DecidableEq A] [MeasurableSpace C] [StandardBorelSpace C] [Nonempty C]
  (μ : Measure (Array (k + 1) (ℕ ⊕ A) C)) [IsFiniteMeasure μ]

/-- The actual finite-group average of the common anchored probability kernel. -/
def symmetricAnchorKernel (c0 : C) :
    Kernel (Array k (Fin (k + 1)) (Finset A → C)) C :=
  FiniteKernelSymmetrization.symmetrize (Equiv.Perm (Fin (k + 1)))
    (canonicalAnchorKernel μ c0) measurable_anchorInputAction

instance symmetricAnchorKernel_markov (c0 : C) :
    IsMarkovKernel (symmetricAnchorKernel μ c0) := by
  unfold symmetricAnchorKernel
  infer_instance

omit [DecidableEq A] in
/-- Exact finite-relabeling invariance holds at every lower observation. -/
theorem symmetricAnchorKernel_invariant (c0 : C) (τ : Equiv.Perm (Fin (k + 1)))
    (y : Array k (Fin (k + 1)) (Finset A → C)) :
    symmetricAnchorKernel μ c0 (relabel τ.toEmbedding y) = symmetricAnchorKernel μ c0 y :=
  FiniteKernelSymmetrization.symmetrize_invariant (Equiv.Perm (Fin (k + 1)))
    (canonicalAnchorKernel μ c0) measurable_anchorInputAction τ.symm y

/-- The averaged kernel preserves the genuine conditional kernel under
every actual anchor law, since all those observation laws coincide. -/
theorem symmetricAnchorKernel_ae_eq (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) :
    symmetricAnchorKernel μ c0 =ᵐ[μ.map (anchorObservation c0 f)] canonicalAnchorKernel μ c0 := by
  rw [anchorObservationLaw_eq hμ c0 f (canonicalAnchor k)]
  exact FiniteKernelSymmetrization.symmetrize_ae_eq (Equiv.Perm (Fin (k + 1)))
    (canonicalAnchorKernel μ c0) measurable_anchorInputAction
    (μ.map (anchorObservation c0 (canonicalAnchor k)))
    (fun τ => canonicalAnchorKernel_ae_invariant μ hμ c0 τ.symm)

/-- One fixed actual sampler, shared by all anchors. -/
def symmetricAnchorSampler (c0 : C) :
    Array k (Fin (k + 1)) (Finset A → C) → I → C :=
  UniversalKernelSampler.sampleKernel (symmetricAnchorKernel μ c0)

omit [DecidableEq A] in
theorem measurable_symmetricAnchorSampler (c0 : C) :
    Measurable (uncurry (symmetricAnchorSampler μ c0)) :=
  UniversalKernelSampler.measurable_sampleKernel _

omit [DecidableEq A] in
theorem symmetricAnchorSampler_invariant (c0 : C) (τ : Equiv.Perm (Fin (k + 1)))
    (y : Array k (Fin (k + 1)) (Finset A → C)) (u : I) :
    symmetricAnchorSampler μ c0 (relabel τ.toEmbedding y) u =
      symmetricAnchorSampler μ c0 y u :=
  UniversalKernelSampler.sampleKernel_eq_of_measure_eq
    (symmetricAnchorKernel μ c0) (symmetricAnchorKernel μ c0)
    (relabel τ.toEmbedding y) y (symmetricAnchorKernel_invariant μ c0 τ y) u

omit [DecidableEq A] in
/-- The exact sampling law at every input is the actual averaged Markov kernel. -/
theorem symmetricAnchorSampler_map (c0 : C)
    (y : Array k (Fin (k + 1)) (Finset A → C)) :
    (volume : Measure I).map (symmetricAnchorSampler μ c0 y) = symmetricAnchorKernel μ c0 y :=
  UniversalKernelSampler.sampleKernel_map _ y

/-- For every anchor, the one symmetric sampler has the original canonical
conditional law almost everywhere under that anchor's actual observation. -/
theorem symmetricAnchorSampler_map_ae (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) :
    ∀ᵐ y ∂μ.map (anchorObservation c0 f),
      (volume : Measure I).map (symmetricAnchorSampler μ c0 y) = canonicalAnchorKernel μ c0 y := by
  filter_upwards [symmetricAnchorKernel_ae_eq μ hμ c0 f] with y hy
  exact (symmetricAnchorSampler_map μ c0 y).trans hy

/-- A concrete common sampler with all required finite symmetries and all
actual anchored conditional laws; no conditional-independence premise is used. -/
theorem exists_symmetricAnchorSampler (hμ : IsExchangeable μ) (c0 : C) :
    ∃ T : Array k (Fin (k + 1)) (Finset A → C) → I → C,
      Measurable (uncurry T) ∧
      (∀ (τ : Equiv.Perm (Fin (k + 1))) y u, T (relabel τ.toEmbedding y) u = T y u) ∧
      (∀ f : Fin (k + 1) ↪ ℕ, ∀ᵐ y ∂μ.map (anchorObservation c0 f),
        (volume : Measure I).map (T y) = canonicalAnchorKernel μ c0 y) :=
  ⟨symmetricAnchorSampler μ c0, measurable_symmetricAnchorSampler μ c0,
    symmetricAnchorSampler_invariant μ c0, symmetricAnchorSampler_map_ae μ hμ c0⟩

variable [Infinite A]

/-- The symmetric sampler also realizes the actual conditional law given
the entire internalized lower array after the concrete finite restriction. -/
theorem symmetricAnchorSampler_map_global_ae (hμ : IsExchangeable μ) (c0 : C)
    (f : Fin (k + 1) ↪ ℕ) :
    ∀ᵐ y ∂μ.map (internalize c0),
      (volume : Measure I).map (symmetricAnchorSampler μ c0 (relabel f y)) =
        condDistrib (anchorColor f) (internalize c0) μ y := by
  have hsample := symmetricAnchorSampler_map_ae μ hμ c0 f
  have hobs : anchorObservation (A := A) c0 f = relabel f ∘ internalize c0 := rfl
  rw [hobs, ← Measure.map_map (measurable_relabel f) (measurable_internalize c0)] at hsample
  have hpull : ∀ᵐ y ∂μ.map (internalize c0),
      (volume : Measure I).map (symmetricAnchorSampler μ c0 (relabel f y)) =
        canonicalAnchorKernel μ c0 (relabel f y) :=
    ae_of_ae_map (measurable_relabel f).aemeasurable hsample
  filter_upwards [hpull, anchor_condDistrib_canonical μ hμ c0 f] with y hy hk
  exact hy.trans hk.symm

end Kernels

end SingletonTransfer.Structure.ExchangeableArray
