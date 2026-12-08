module

public import SingletonTransfer.Structure.ExchangeableArrayInternalization
public import SingletonTransfer.Structure.ExchangeableArrayConditionalIndependence

/-!
# Exact information retained by internalization

The pullback sigma-algebra of the actual lower-rank encoded array is exactly
the base information used in the conditional-independence theorem.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ArrayCoordinateInformation

variable {k : ℕ} {V A C : Type*} [MeasurableSpace C]

theorem subset_main_iff_toRight_eq_empty (e : Finset (V ⊕ A)) :
    (e : Set (V ⊕ A)) ⊆ Set.range Sum.inl ↔ e.toRight = ∅ := by
  constructor
  · intro h
    apply Finset.eq_empty_of_forall_notMem
    intro a ha
    obtain ⟨v, hv⟩ := h (Finset.mem_toRight.mp ha)
    cases hv
  · intro h x hx
    cases x with
    | inl v => exact ⟨v, rfl⟩
    | inr a =>
        have ha : a ∈ e.toRight := Finset.mem_toRight.mpr hx
        rw [h] at ha
        exact False.elim (Finset.notMem_empty a ha)

theorem mem_main_top_iff (e : Face (k + 1) (V ⊕ A)) :
    e ∈ topFaces (k + 1) (Set.range Sum.inl) ↔ IsMainTopFace e := by
  change (e.val.card = k + 1 ∧ _) ↔ (_ ∧ e.val.card = k + 1)
  rw [subset_main_iff_toRight_eq_empty, and_comm]

theorem mem_main_base_iff (e : Face (k + 1) (V ⊕ A)) :
    e ∈ baseFaces (k + 1) (Set.range Sum.inl) ↔ e.val.toLeft.card ≤ k := by
  change (¬ e ∈ topFaces (k + 1) (Set.range Sum.inl)) ↔ _
  rw [mem_main_top_iff, left_card_le_iff_not_mainTop]

/-- Internalization reads only actual lower and auxiliary information. -/
theorem measurable_internalize_base (c0 : C) :
    Measurable[baseInfo (C := C) (k + 1) (Set.range (@Sum.inl V A))]
      (internalize (k := k) (V := V) (A := A) c0) := by
  let : MeasurableSpace (Array (k + 1) (V ⊕ A) C) :=
    baseInfo (C := C) (k + 1) (Set.range Sum.inl)
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  by_cases h : a.val.card + b.card ≤ k + 1
  · have he : internalFace a b h ∈ baseFaces (k + 1) (Set.range Sum.inl) := by
      rw [mem_main_base_iff, internalFace_toLeft]
      exact a.property
    simpa only [internalize, dite_eq_left h, id_eq, baseInfo] using
      measurable_coordinate (id : Array (k + 1) (V ⊕ A) C → _) _ he
  · simpa only [internalize, dite_eq_right h] using
      (measurable_const : Measurable[baseInfo (C := C) (k + 1) (Set.range Sum.inl)]
        (fun _ : Array (k + 1) (V ⊕ A) C => c0))

/-- The encoding preserves exactly the base sigma-algebra, not just its
finite-dimensional observations or almost-everywhere classes. -/
theorem internalize_comap_eq_baseInfo (c0 : C) :
    MeasurableSpace.comap (internalize (k := k) (V := V) (A := A) c0)
      MeasurableSpace.pi = baseInfo (C := C) (k + 1) (Set.range Sum.inl) := by
  apply le_antisymm (measurable_internalize_base c0).comap_le
  rw [baseInfo, sigma_eq_iSup]
  apply iSup_le
  intro e
  have he : e.val.val.toLeft.card ≤ k := (mem_main_base_iff e.val).mp e.property
  rw [← measurable_iff_comap_le]
  let m := MeasurableSpace.comap
    (internalize (k := k) (V := V) (A := A) c0) MeasurableSpace.pi
  have hm : @Measurable (Array (k + 1) (V ⊕ A) C) (Array k V (Finset A → C))
      m MeasurableSpace.pi (internalize c0) := measurable_iff_comap_le.mpr le_rfl
  have hd := (measurable_decodeInternalizedFace (C := C) e.val he).comp hm
  simpa only [m, Function.comp_def, decodeInternalizedFace_internalize, id_eq] using hd

end SingletonTransfer.Structure.ExchangeableArray
