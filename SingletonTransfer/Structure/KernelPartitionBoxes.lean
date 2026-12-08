module

public import SingletonTransfer.Structure.KernelPartitionSign

/-!
# Rectangular testing on a triple product

The measurable boxes form a generating semiring even when the measurable
space itself is not countably generated. This makes the passage from
integrated three-point tests to an almost-everywhere inequality unconditional.
-/

@[expose] public section

namespace SingletonTransfer.Structure.ZeroKernel

open MeasureTheory MeasurableSpace Set Filter
open scoped ENNReal BigOperators symmDiff

universe u
variable {X : Type u} [MeasurableSpace X]

/-- Measurable boxes in a threefold product. -/
def measurableBoxes3 (X : Type u) [MeasurableSpace X] : Set (Set ((X × X) × X)) :=
  {s | ∃ a b c : Set X, MeasurableSet a ∧ MeasurableSet b ∧ MeasurableSet c ∧
    s = (a ×ˢ b) ×ˢ c}

theorem univ_mem_measurableBoxes3 : univ ∈ measurableBoxes3 X :=
  ⟨univ, univ, univ, MeasurableSet.univ, MeasurableSet.univ, MeasurableSet.univ, by simp⟩

theorem isSetSemiring_measurableBoxes3 : IsSetSemiring (measurableBoxes3 X) := by
  classical
  constructor
  · exact ⟨∅, ∅, ∅, MeasurableSet.empty, MeasurableSet.empty, MeasurableSet.empty, by simp⟩
  · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩ _ ⟨d, e, f, hd, he, hf, rfl⟩
    refine ⟨a ∩ d, b ∩ e, c ∩ f, ha.inter hd, hb.inter he, hc.inter hf, ?_⟩
    ext p
    simp only [mem_inter_iff, mem_prod]
    tauto
  · rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩ _ ⟨d, e, f, hd, he, hf, rfl⟩
    let U : Set ((X × X) × X) := ((a \ d) ×ˢ b) ×ˢ c
    let V : Set ((X × X) × X) := ((a ∩ d) ×ˢ (b \ e)) ×ˢ c
    let W : Set ((X × X) × X) := ((a ∩ d) ×ˢ (b ∩ e)) ×ˢ (c \ f)
    have hUV : Disjoint U V := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact hp.1.1.2 hq.1.1.2
    have hUW : Disjoint U W := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact hp.1.1.2 hq.1.1.2
    have hVW : Disjoint V W := by
      rw [Set.disjoint_left]
      intro p hp hq
      exact hp.1.2.2 hq.1.2.2
    refine ⟨{U, V, W}, ?_, ?_, ?_⟩
    · intro s hs
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with rfl | rfl | rfl
      · exact ⟨a \ d, b, c, ha.diff hd, hb, hc, rfl⟩
      · exact ⟨a ∩ d, b \ e, c, ha.inter hd, hb.diff he, hc, rfl⟩
      · exact ⟨a ∩ d, b ∩ e, c \ f, ha.inter hd, hb.inter he, hc.diff hf, rfl⟩
    · intro s hs t ht hst
      simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hs ht
      rcases hs with rfl | rfl | rfl <;> rcases ht with rfl | rfl | rfl <;>
        simp_all [Function.onFun, disjoint_comm]
    · ext p
      simp only [Finset.coe_insert, Finset.coe_singleton, sUnion_insert, sUnion_singleton,
        mem_union, Set.mem_sdiff, mem_prod, U, V, W, mem_inter_iff]
      tauto

theorem generateFrom_measurableBoxes3 :
    generateFrom (measurableBoxes3 X) = (inferInstance : MeasurableSpace ((X × X) × X)) := by
  have heq : measurableBoxes3 X =
      image2 (· ×ˢ ·)
        (image2 (· ×ˢ ·) {s : Set X | MeasurableSet s} {s : Set X | MeasurableSet s})
        {s : Set X | MeasurableSet s} := by
    ext s
    simp only [measurableBoxes3, Set.mem_ofPred_eq, mem_image2]
    constructor
    · rintro ⟨a, b, c, ha, hb, hc, rfl⟩
      exact ⟨a ×ˢ b, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
    · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, c, hc, rfl⟩
      exact ⟨a, b, c, ha, hb, hc, rfl⟩
  rw [heq]
  apply generateFrom_eq_prod generateFrom_prod generateFrom_measurableSet _
    isCountablySpanning_measurableSet
  exact isCountablySpanning_measurableSet.prod isCountablySpanning_measurableSet

/-- Sign testing on all boxes suffices; no separability of the measurable space
is used. -/
theorem ae_nonneg_of_box_integrals {μ : Measure X} [IsFiniteMeasure μ]
    {f : ((X × X) × X) → ℝ} (hf : Integrable f ((μ.prod μ).prod μ))
    {C : ℝ} (hC : 0 < C) (hbound : ∀ p, ‖f p‖ ≤ C)
    (hbox : ∀ a b c : Set X, MeasurableSet a → MeasurableSet b → MeasurableSet c →
      0 ≤ ∫ p in (a ×ˢ b) ×ˢ c, f p ∂((μ.prod μ).prod μ)) :
    ∀ᵐ p ∂((μ.prod μ).prod μ), 0 ≤ f p := by
  apply ae_nonneg_of_setIntegral_nonneg_on_semiring isSetSemiring_measurableBoxes3
    univ_mem_measurableBoxes3 generateFrom_measurableBoxes3.symm hf hC hbound
  rintro _ ⟨a, b, c, ha, hb, hc, rfl⟩
  exact hbox a b c ha hb hc

end SingletonTransfer.Structure.ZeroKernel
