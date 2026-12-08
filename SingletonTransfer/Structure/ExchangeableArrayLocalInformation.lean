module

public import SingletonTransfer.Structure.ExchangeableArrayInternalInformation

/-!
# Exact local information retained by the lower-rank encoding

Around a full-rank pure main face, retain the internalized colors of just
the lower main faces contained in that face.  Their pullback sigma-algebra
is exactly the original local information with all auxiliary vertices.

The proof constructs actual mixed source faces and actual measurable
decoders in both directions.  The equality is an equality of sigma-algebras,
not only an almost-everywhere or finite-marginal identity.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.ExchangeableArray

open MeasureTheory ArrayCoordinateInformation

variable {k : ℕ} {V A C : Type*} [MeasurableSpace C]

/-- Lower main faces contained in the protected face's main vertex set. -/
def localLowerFaces (e : Face (k + 1) (V ⊕ A)) : Set (Face k V) :=
  {a | a.val ⊆ e.val.toLeft}

/-- Restrict the actual lower-rank encoded array to the protected main face. -/
def localInternalize (c0 : C) (e : Face (k + 1) (V ⊕ A))
    (x : Array (k + 1) (V ⊕ A) C) : localLowerFaces e → Finset A → C :=
  fun a => internalize c0 x a.val

theorem measurable_localInternalize (c0 : C) (e : Face (k + 1) (V ⊕ A)) :
    Measurable (localInternalize c0 e) :=
  .of_eval fun a => (measurable_pi_apply a.val).comp (measurable_internalize c0)

/-- A local source face has main vertices only inside the protected face. -/
theorem localFace_toLeft_subset (e f : Face (k + 1) (V ⊕ A))
    (hf : f ∈ localFaces e (Set.range Sum.inr)) : f.val.toLeft ⊆ e.val.toLeft := by
  intro v hv
  rcases hf.1 (Finset.mem_toLeft.mp hv) with hve | hva
  · exact Finset.mem_toLeft.mpr hve
  · obtain ⟨a, ha⟩ := hva
    cases ha

/-- Excluding the protected pure main top face forces every local face's
main component to have rank at most k. -/
theorem localFace_left_card_le (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e)
    (f : Face (k + 1) (V ⊕ A)) (hf : f ∈ localFaces e (Set.range Sum.inr)) :
    f.val.toLeft.card ≤ k := by
  have hdisjoint : Disjoint (Set.range (@Sum.inl V A)) (Set.range (@Sum.inr V A)) := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v, rfl⟩ ⟨a, ha⟩
    cases ha
  exact (mem_main_base_iff f).mp
    (localFaces_subset_baseFaces hdisjoint e ((mem_main_top_iff e).mpr he) hf)

/-- Every valid read of a retained lower color is an actual local source
coordinate, and cannot be the protected top face itself. -/
theorem internalFace_mem_localFaces (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e)
    (a : Face k V) (ha : a ∈ localLowerFaces e) (b : Finset A)
    (h : a.val.card + b.card ≤ k + 1) :
    internalFace a b h ∈ localFaces e (Set.range Sum.inr) := by
  constructor
  · intro x hx
    cases x with
    | inl v =>
        apply Or.inl
        apply Finset.mem_toLeft.mp
        apply ha
        change Sum.inl v ∈ a.val.disjSum b at hx
        exact Finset.inl_mem_disjSum.mp hx
    | inr u => exact Or.inr ⟨u, rfl⟩
  · have hnot : ¬ IsMainTopFace (internalFace a b h) :=
      (left_card_le_iff_not_mainTop _).mp (internalFace_left_card_le a b h)
    intro hEq
    exact hnot (hEq.symm ▸ he)

/-- Local internalization is measurable using exactly the genuine local
auxiliary information around a pure main top face. -/
theorem measurable_localInternalize_localInfo (c0 : C)
    (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e) :
    Measurable[localInfo (C := C) e (Set.range Sum.inr)] (localInternalize c0 e) := by
  let : MeasurableSpace (Array (k + 1) (V ⊕ A) C) :=
    localInfo (C := C) e (Set.range Sum.inr)
  apply Measurable.of_eval
  intro a
  apply Measurable.of_eval
  intro b
  by_cases h : a.val.val.card + b.card ≤ k + 1
  · have hlocal := internalFace_mem_localFaces e he a.val a.property b h
    simpa only [localInternalize, internalize, dite_eq_left h, id_eq, localInfo] using
      measurable_coordinate (id : Array (k + 1) (V ⊕ A) C → _)
        (localFaces e (Set.range Sum.inr)) hlocal
  · simpa only [localInternalize, internalize, dite_eq_right h] using
      (measurable_const : Measurable[localInfo (C := C) e (Set.range Sum.inr)]
        (fun _ : Array (k + 1) (V ⊕ A) C => c0))

/-- The actual lower local face at which a local source coordinate is stored. -/
def lowerFaceOfLocalFace (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e)
    (f : Face (k + 1) (V ⊕ A)) (hf : f ∈ localFaces e (Set.range Sum.inr)) :
    localLowerFaces e :=
  ⟨⟨f.val.toLeft, localFace_left_card_le e he f hf⟩, localFace_toLeft_subset e f hf⟩

/-- Decode a local source coordinate from only the local lower colors. -/
def decodeLocalInternalizedFace (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e)
    (f : Face (k + 1) (V ⊕ A)) (hf : f ∈ localFaces e (Set.range Sum.inr))
    (y : localLowerFaces e → Finset A → C) : C :=
  y (lowerFaceOfLocalFace e he f hf) f.val.toRight

theorem measurable_decodeLocalInternalizedFace
    (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e)
    (f : Face (k + 1) (V ⊕ A)) (hf : f ∈ localFaces e (Set.range Sum.inr)) :
    Measurable (decodeLocalInternalizedFace (C := C) e he f hf) :=
  (measurable_pi_apply f.val.toRight).comp
    (measurable_pi_apply (lowerFaceOfLocalFace e he f hf))

omit [MeasurableSpace C] in
@[simp]
theorem decodeLocalInternalizedFace_localInternalize (c0 : C)
    (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e)
    (f : Face (k + 1) (V ⊕ A)) (hf : f ∈ localFaces e (Set.range Sum.inr))
    (x : Array (k + 1) (V ⊕ A) C) :
    decodeLocalInternalizedFace e he f hf (localInternalize c0 e x) = x f :=
  decodeInternalizedFace_internalize c0 x f (localFace_left_card_le e he f hf)

omit [MeasurableSpace C] in
/-- The local lower code retains exactly the local source observations. -/
theorem localInternalize_eq_iff (c0 : C) (e : Face (k + 1) (V ⊕ A))
    (he : IsMainTopFace e) (x y : Array (k + 1) (V ⊕ A) C) :
    localInternalize c0 e x = localInternalize c0 e y ↔
      ∀ f ∈ localFaces e (Set.range Sum.inr), x f = y f := by
  constructor
  · intro h f hf
    have hd := congrArg (decodeLocalInternalizedFace e he f hf) h
    simpa only [decodeLocalInternalizedFace_localInternalize] using hd
  · intro hxy
    funext a b
    change internalize c0 x a.val b = internalize c0 y a.val b
    by_cases h : a.val.val.card + b.card ≤ k + 1
    · rw [internalize_of_admissible _ _ _ _ h, internalize_of_admissible _ _ _ _ h]
      exact hxy _ (internalFace_mem_localFaces e he a.val a.property b h)
    · rw [internalize_of_inadmissible _ _ _ _ h, internalize_of_inadmissible _ _ _ _ h]

/-- Exact sigma-algebra equality between the local lower code and all
original local coordinates except the protected pure main top face. -/
theorem localInternalize_comap_eq_localInfo (c0 : C)
    (e : Face (k + 1) (V ⊕ A)) (he : IsMainTopFace e) :
    MeasurableSpace.comap (localInternalize c0 e) MeasurableSpace.pi =
      localInfo (C := C) e (Set.range Sum.inr) := by
  apply le_antisymm (measurable_localInternalize_localInfo c0 e he).comap_le
  rw [localInfo, sigma_eq_iSup]
  apply iSup_le
  intro f
  rw [← measurable_iff_comap_le]
  let m := MeasurableSpace.comap (localInternalize c0 e) MeasurableSpace.pi
  have hm : @Measurable (Array (k + 1) (V ⊕ A) C) (localLowerFaces e → Finset A → C)
      m MeasurableSpace.pi (localInternalize c0 e) := measurable_iff_comap_le.mpr le_rfl
  have hd := (measurable_decodeLocalInternalizedFace (C := C) e he f.val f.property).comp hm
  simpa only [m, Function.comp_def, decodeLocalInternalizedFace_localInternalize, id_eq] using hd

end SingletonTransfer.Structure.ExchangeableArray
