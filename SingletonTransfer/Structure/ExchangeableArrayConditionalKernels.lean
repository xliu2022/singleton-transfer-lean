module

public import SingletonTransfer.Structure.ExchangeableArrayLocalInformation
public import SingletonTransfer.Structure.ConditionalDistributionLocalization
public import SingletonTransfer.Structure.ConditionalProductLaw

/-!
# Actual localized conditional kernels for the top layer

The conditional distribution of a pure main top coordinate, given the
whole internalized lower array, is almost everywhere the pullback of its
conditional distribution given only the local lower colors.  Locality is
derived from actual exchangeability and an infinite auxiliary vertex set.

The actual conditional independence theorem then identifies the joint law
of the lower array and any finite family of distinct top coordinates with
the base law composed with the genuine finite product of these localized
conditional kernels.  Neither locality nor conditional independence is an
input field or a new assumption.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ProbabilityTheory Filter ArrayCoordinateInformation
open scoped ENNReal ProbabilityTheory MeasureTheory

variable {k : ℕ} {V A C : Type*} [MeasurableSpace C]

/-- Restrict an actual global lower array to the lower faces in one main face. -/
def internalizedRestriction (e : Face (k + 1) (V ⊕ A))
    (y : Array k V (Finset A → C)) : localLowerFaces e → Finset A → C :=
  fun a => y a.val

theorem measurable_internalizedRestriction (e : Face (k + 1) (V ⊕ A)) :
    Measurable (internalizedRestriction (C := C) e) :=
  .of_eval fun a => measurable_pi_apply a.val

omit [MeasurableSpace C] in
theorem localInternalize_eq_restriction_comp (c0 : C)
    (e : Face (k + 1) (V ⊕ A)) :
    localInternalize c0 e = internalizedRestriction e ∘ internalize c0 := rfl

private theorem sum_main_auxiliary_disjoint :
    Disjoint (Set.range (@Sum.inl V A)) (Set.range (@Sum.inr V A)) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨v, rfl⟩ ⟨a, ha⟩
  cases ha

section Kernels

variable [StandardBorelSpace C] [Nonempty C]
  (μ : Measure (Array (k + 1) (V ⊕ A) C)) [IsFiniteMeasure μ]

/-- The genuine conditional distribution using only the local lower colors. -/
def localTopKernel (c0 : C) (e : Face (k + 1) (V ⊕ A)) :
    Kernel (localLowerFaces e → Finset A → C) C :=
  condDistrib (fun x : Array (k + 1) (V ⊕ A) C => x e) (localInternalize c0 e) μ

instance localTopKernel_isMarkov (c0 : C) (e : Face (k + 1) (V ⊕ A)) :
    IsMarkovKernel (localTopKernel μ c0 e) := by
  unfold localTopKernel
  infer_instance

/-- The local top kernel viewed as a kernel on the full lower array. -/
def localizedTopKernel (c0 : C) (e : Face (k + 1) (V ⊕ A)) :
    Kernel (Array k V (Finset A → C)) C :=
  (localTopKernel μ c0 e).comap (internalizedRestriction e)
    (measurable_internalizedRestriction e)

instance localizedTopKernel_isMarkov (c0 : C) (e : Face (k + 1) (V ⊕ A)) :
    IsMarkovKernel (localizedTopKernel μ c0 e) := by
  unfold localizedTopKernel
  infer_instance

@[simp]
theorem localizedTopKernel_apply (c0 : C) (e : Face (k + 1) (V ⊕ A))
    (y : Array k V (Finset A → C)) :
    localizedTopKernel μ c0 e y = localTopKernel μ c0 e (internalizedRestriction e y) := rfl

variable [DecidableEq V] [DecidableEq A] [Infinite A]

/-- Actual exchangeability localizes the genuine top conditional kernel.
The almost-everywhere equality is equality of the full probability measures. -/
theorem top_condDistrib_localized (hμ : IsExchangeable μ) (c0 : C)
    (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e) :
    condDistrib (fun x : Array (k + 1) (V ⊕ A) C => x e) (internalize c0) μ =ᵐ[μ.map (internalize c0)]
      localizedTopKernel μ c0 e := by
  apply condDistrib_ae_eq_comap_of_condExp
    (fun x : Array (k + 1) (V ⊕ A) C => x e)
    (internalize c0) (localInternalize c0 e)
    (measurable_pi_apply e) (measurable_internalize c0) (measurable_localInternalize c0 e)
    (internalizedRestriction e) (measurable_internalizedRestriction e)
    (localInternalize_eq_restriction_comp c0 e)
  intro s hs
  classical
  rw [internalize_comap_eq_baseInfo c0, localInternalize_comap_eq_localInfo c0 e he]
  have hA : (Set.range (@Sum.inr V A)).Infinite :=
    Set.infinite_range_of_injective Sum.inr_injective
  have hi : MemLp (((fun x : Array (k + 1) (V ⊕ A) C => x e) ⁻¹' s).indicator
      (fun _ => (1 : ℝ))) 2 μ :=
    (memLp_const (1 : ℝ)).indicator (hs.preimage (measurable_pi_apply e))
  have heq : (fun x : Array (k + 1) (V ⊕ A) C =>
      s.indicator (fun _ : C => (1 : ℝ)) (x e)) =
      ((fun x : Array (k + 1) (V ⊕ A) C => x e) ⁻¹' s).indicator (fun _ => (1 : ℝ)) := by
    funext x
    rfl
  have hmem : MemLp (fun x : Array (k + 1) (V ⊕ A) C =>
      s.indicator (fun _ : C => (1 : ℝ)) (x e)) 2 μ := by
    rw [heq]
    exact hi
  have hbase := conditionalExpectation_top_given_other hμ hA sum_main_auxiliary_disjoint
    e ((mem_main_top_iff e).mpr he) (s.indicator (fun _ : C => (1 : ℝ))) hmem
  have hlocal := conditionalExpectation_local hμ e (Set.range Sum.inr) hA
    (s.indicator (fun _ : C => (1 : ℝ))) hmem
  simpa only [heq] using hbase.symm.trans hlocal

end Kernels

section TopIndependence

variable [DecidableEq V] [DecidableEq A] [Infinite A]
  [StandardBorelSpace (Array (k + 1) (V ⊕ A) C)]
  {μ : Measure (Array (k + 1) (V ⊕ A) C)} [IsFiniteMeasure μ]

/-- The proved top-layer conditional independence, conditioned on the
actual lower encoding rather than an abstractly named base sigma-algebra. -/
theorem top_coordinates_conditionally_independent_internalize
    (hμ : IsExchangeable μ) (c0 : C) :
    iCondIndepFun (MeasurableSpace.comap (internalize c0) MeasurableSpace.pi)
      (measurable_internalize c0).comap_le
      (fun e : topFaces (k + 1) (Set.range (@Sum.inl V A)) =>
        fun x : Array (k + 1) (V ⊕ A) C => x e.val) μ := by
  have hA : (Set.range (@Sum.inr V A)).Infinite :=
    Set.infinite_range_of_injective Sum.inr_injective
  simpa only [internalize_comap_eq_baseInfo] using
    (top_coordinates_conditionally_independent hμ hA sum_main_auxiliary_disjoint)

/-- Selecting distinct top coordinates preserves their actual conditional
independence; the embedding prevents repeated coordinates. -/
theorem topFamily_conditionally_independent_internalize {ι : Type*}
    (hμ : IsExchangeable μ) (c0 : C)
    (e : ι ↪ topFaces (k + 1) (Set.range (@Sum.inl V A))) :
    iCondIndepFun (MeasurableSpace.comap (internalize c0) MeasurableSpace.pi)
      (measurable_internalize c0).comap_le
      (fun i => fun x : Array (k + 1) (V ⊕ A) C => x (e i).val) μ :=
  Kernel.iIndepFun.precomp e.injective (top_coordinates_conditionally_independent_internalize hμ c0)

end TopIndependence

section FiniteJointLaw

variable {ι : Type*} [Fintype ι] [DecidableEq V] [DecidableEq A] [Infinite A]
  [StandardBorelSpace C] [Nonempty C]
  [StandardBorelSpace (Array (k + 1) (V ⊕ A) C)]
  {μ : Measure (Array (k + 1) (V ⊕ A) C)} [IsFiniteMeasure μ]

/-- The actual tuple conditional distribution is the finite product of the
local top kernels pulled back by their individual local restrictions. -/
theorem topFamily_condDistrib_localized (hμ : IsExchangeable μ) (c0 : C)
    (e : ι ↪ topFaces (k + 1) (Set.range (@Sum.inl V A))) :
    condDistrib (fun x : Array (k + 1) (V ⊕ A) C => fun i => x (e i).val)
      (internalize c0) μ =ᵐ[μ.map (internalize c0)]
        finiteProductKernel (fun i => localizedTopKernel μ c0 (e i).val) := by
  have hprod := condDistrib_pi_eq_finiteProductKernel
    (fun i => fun x : Array (k + 1) (V ⊕ A) C => x (e i).val) (internalize c0)
    (fun i => measurable_pi_apply (e i).val) (measurable_internalize c0)
    (topFamily_conditionally_independent_internalize hμ c0 e)
  apply hprod.trans
  have hcoord : ∀ᵐ y ∂μ.map (internalize c0), ∀ i,
      condDistrib (fun x : Array (k + 1) (V ⊕ A) C => x (e i).val) (internalize c0) μ y =
        localizedTopKernel μ c0 (e i).val y :=
    ae_all_iff.mpr (fun i => top_condDistrib_localized μ hμ c0 (e i).val
      ((mem_main_top_iff (e i).val).mp (e i).property))
  filter_upwards [hcoord] with y hy
  change Measure.pi (fun i => condDistrib
      (fun x : Array (k + 1) (V ⊕ A) C => x (e i).val) (internalize c0) μ y) =
    Measure.pi (fun i => localizedTopKernel μ c0 (e i).val y)
  congr 1
  funext i
  exact hy i

/-- Exact finite-dimensional joint law of the actual lower array and any
finite distinct top-face family, using the actual localized kernels. -/
theorem jointLaw_topFamily_localized (hμ : IsExchangeable μ) (c0 : C)
    (e : ι ↪ topFaces (k + 1) (Set.range (@Sum.inl V A))) :
    μ.map (fun x : Array (k + 1) (V ⊕ A) C =>
      (internalize c0 x, fun i => x (e i).val)) =
      μ.map (internalize c0) ⊗ₘ finiteProductKernel (fun i => localizedTopKernel μ c0 (e i).val) :=
  (condDistrib_ae_eq_iff_measure_eq_compProd
    (measurable_internalize c0).aemeasurable
    (Measurable.of_eval fun i => measurable_pi_apply (e i).val).aemeasurable _).mp
      (topFamily_condDistrib_localized hμ c0 e)

end FiniteJointLaw

end SingletonTransfer.Structure.ExchangeableArray
