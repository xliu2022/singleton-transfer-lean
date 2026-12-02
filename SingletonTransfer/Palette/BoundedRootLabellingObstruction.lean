module

public import SingletonTransfer.Palette.RootLabellingPullback
public import SingletonTransfer.Palette.TupleSupport
public import SingletonTransfer.Palette.Embeddings

/-!
# Bounded full-support witnesses for an invalid root labelling

A repeated root is witnessed on one actual tuple. A forbidden data admission
is witnessed on the images of its colors that occur in tuples. Isolated source
colors are retained by mapping them to one existing supported data color.
Every witness is an actual induced subpalette and has a canonical member in
the finite root-pattern catalogue.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

universe u v w
variable {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
  [∀ i, Fintype (W i)] {q H : ℕ}

attribute [local instance] Classical.propDecidable

theorem exists_bounded_invalid_root_induce
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H)
    (Q : Palette 3 V) (hQ : Q.Rainbow) (ρ : V → Option (Fin q))
    (hinvalid : ¬ ValidRootLabelling A Q ρ) :
    ∃ U : Finset V, U.card ≤ H ∧ (Q.induce U).Rainbow ∧
      (Q.induce U).FullTupleSupport ∧ (Q.induce U).tuples.Nonempty ∧
        ¬ ValidRootLabelling A (Q.induce U) (fun v => ρ v.val) := by
  by_cases hnr : NoRepeatedRootLabels Q ρ
  · have hD : ¬ Deficient A (Q.induce (rootDataColors ρ)) :=
      fun hD => hinvalid ⟨hnr, hD⟩
    obtain ⟨b, ⟨g⟩⟩ := not_deficient_iff.mp hD
    let base : Hom (A b) Q := (Q.induceHom (rootDataColors ρ)).comp g
    let T := (A b).image base
    have hT : T.tuples ⊆ Q.tuples := by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact base.map_tuple s hs
    have hTne : T.tuples.Nonempty := by
      obtain ⟨t, ht⟩ := hA b
      exact ⟨base ∘ t, (A b).toImage base |>.map_tuple t ht⟩
    let U := T.tupleSupport
    have hUne : U.Nonempty := T.tupleSupport_nonempty (by decide) hTne
    have hcard : U.card ≤ H := ((A b).card_tupleSupport_image_le base).trans (hH b)
    have hnone : ∀ v ∈ U, ρ v = none := by
      intro v hv
      obtain ⟨t, ht, i, rfl⟩ := (T.mem_tupleSupport v).mp hv
      obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
      exact (mem_rootDataColors ρ (g (s i)).val).mp (g (s i)).property
    let into : Hom (A b) (Q.induce U) :=
      ((homOfSubset hT).induce U U (fun _ hv => hv)).comp
        ((T.toTupleSupport hUne).comp ((A b).toImage base))
    have intoData : Hom (A b)
        ((Q.induce U).induce (rootDataColors (fun v : U => ρ v.val))) :=
      into.toInduce _ (fun v =>
        (mem_rootDataColors _ (into v)).mpr (hnone (into v).val (into v).property))
    refine ⟨U, hcard, hQ.induce U, fullTupleSupport_induce_support hT,
      induce_support_tuples_nonempty hT hTne, ?_⟩
    exact fun hvalid => hvalid.2 b ⟨intoData⟩
  · obtain ⟨t, ht, i, j, r, hij, hi, hj⟩ :=
      (not_noRepeatedRootLabels_iff Q ρ).mp hnr
    let T : Palette 3 V := ⟨{t}⟩
    have htT : t ∈ T.tuples := Finset.mem_singleton_self _
    have hT : T.tuples ⊆ Q.tuples := by
      intro s hs
      exact Finset.mem_singleton.mp hs ▸ ht
    have hTne : T.tuples.Nonempty := ⟨t, htT⟩
    let U := T.tupleSupport
    have hcard : U.card ≤ 3 := by
      have he : U = Finset.univ.image t := by
        simp only [U, tupleSupport, T, Finset.singleton_biUnion]
      rw [he]
      exact Finset.card_image_le.trans_eq (by simp)
    let s : Fin 3 → U := fun l => ⟨t l, T.tuple_mem_support htT l⟩
    have hs : s ∈ (Q.induce U).tuples := mem_induce.mpr ht
    refine ⟨U, hcard.trans hH3, hQ.induce U, fullTupleSupport_induce_support hT,
      induce_support_tuples_nonempty hT hTne, ?_⟩
    intro hvalid
    exact hij (hvalid.1 s hs i j r hi hj)

/-- The witness is a genuine bounded catalogue pattern with an injective,
label-preserving map to the original palette. -/
theorem exists_rootPatternCatalogue_obstruction
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H)
    (Q : Palette 3 V) (hQ : Q.Rainbow) (ρ : V → Option (Fin q))
    (hinvalid : ¬ ValidRootLabelling A Q ρ) :
    ∃ B : RootPatternCatalogue A q H, ∃ f : Hom B.palette Q,
      Function.Injective f ∧ ∀ v, ρ (f v) = B.labels v := by
  obtain ⟨U, hcard, hrainbow, hsupport, hne, hbad⟩ :=
    exists_bounded_invalid_root_induce A hA hH3 hH Q hQ ρ hinvalid
  let P := Q.induce U
  let e := Fintype.equivFin U
  let labels : Fin (Fintype.card U) → Option (Fin q) := fun v => ρ (e.symm v).val
  have hcard' : Fintype.card U ≤ H := by simpa only [Fintype.card_coe] using hcard
  have hmodelbad : ¬ ValidRootLabelling A P.finiteModel.palette labels := by
    apply not_validRootLabelling_of_hom (P.toImage e) hbad
    intro v
    exact congrArg (fun x : U => ρ x.val) (e.symm_apply_apply v)
  have hmodelne : P.finiteModel.palette.tuples.Nonempty := by
    obtain ⟨t, ht⟩ := hne
    exact ⟨e ∘ t, (P.toImage e).map_tuple t ht⟩
  let B : RootPatternCatalogue A q H :=
    ⟨⟨⟨Fintype.card U, Nat.lt_succ_iff.mpr hcard'⟩, P.finiteModel.palette, labels⟩,
      hrainbow.finiteModel, hsupport.finiteModel, hmodelne, hmodelbad⟩
  let f : Hom B.palette Q := (Q.induceHom U).comp (imageEquivBack P e)
  refine ⟨B, f, ?_, ?_⟩
  · exact Subtype.val_injective.comp e.symm.injective
  · intro v
    rfl

/-- The finite catalogue detects validity exactly by genuine labelled
homomorphisms; injectivity is already available for the reverse direction. -/
theorem validRootLabelling_iff_no_catalogue_hom
    (A : ∀ i, Palette 3 (W i)) (hA : ∀ i, (A i).tuples.Nonempty)
    (hH3 : 3 ≤ H) (hH : ∀ i, Fintype.card (W i) ≤ H)
    (Q : Palette 3 V) (hQ : Q.Rainbow) (ρ : V → Option (Fin q)) :
    ValidRootLabelling A Q ρ ↔
      ∀ B : RootPatternCatalogue A q H, ∀ f : Hom B.palette Q,
        ¬ (∀ v, ρ (f v) = B.labels v) := by
  constructor
  · intro hvalid B f hlabels
    exact B.invalid (hvalid.pullback f hlabels)
  · intro hnone
    by_contra hinvalid
    obtain ⟨B, f, _, hlabels⟩ :=
      exists_rootPatternCatalogue_obstruction A hA hH3 hH Q hQ ρ hinvalid
    exact hnone B f hlabels

end SingletonTransfer.Palette
