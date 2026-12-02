module

public import SingletonTransfer.Palette.EncodedFaceFamily
public import SingletonTransfer.Palette.TupleSupport
public import SingletonTransfer.Density.DirectedHomomorphism

/-! Computable incidence palettes on actual shadow faces. Every ordering
of the original full vertex set is retained, including its isolates. -/

@[expose] public section

namespace SingletonTransfer

open Finset

universe u v w

namespace Palette

variable {k : ℕ} {V : Type u} [DecidableEq V]

def finiteTupleSupport (P : Palette k V) : Finset V :=
  P.tuples.biUnion fun t => univ.image t

@[simp] theorem mem_finiteTupleSupport (P : Palette k V) (v : V) :
    v ∈ P.finiteTupleSupport ↔ ∃ t ∈ P.tuples, ∃ j, t j = v := by
  simp only [finiteTupleSupport, mem_biUnion, Finset.mem_image, mem_univ, true_and]

theorem finiteTupleSupport_eq (P : Palette k V) : P.finiteTupleSupport = P.tupleSupport := by
  ext v
  simp only [mem_finiteTupleSupport, mem_tupleSupport]

def finiteSupportPalette (P : Palette k V) : Palette k P.finiteTupleSupport where
  tuples := univ.filter fun t => Subtype.val ∘ t ∈ P.tuples

@[simp] theorem mem_finiteSupportPalette (P : Palette k V)
    (t : Fin k → P.finiteTupleSupport) :
    t ∈ P.finiteSupportPalette.tuples ↔ Subtype.val ∘ t ∈ P.tuples := by
  simp only [finiteSupportPalette, mem_filter, mem_univ, true_and]

theorem finite_tuple_mem_support (P : Palette k V) {t : Fin k → V}
    (ht : t ∈ P.tuples) (j : Fin k) : t j ∈ P.finiteTupleSupport :=
  (P.mem_finiteTupleSupport _).mpr ⟨t, ht, j, rfl⟩

def finiteSupportInclusion (P : Palette k V) : Hom P.finiteSupportPalette P where
  toFun := Subtype.val
  map_tuple := fun _ h => (P.mem_finiteSupportPalette _).mp h

theorem Rainbow.finiteSupportPalette {P : Palette k V} (hP : P.Rainbow) :
    P.finiteSupportPalette.Rainbow := by
  intro t ht i j hij
  apply hP _ ((P.mem_finiteSupportPalette _).mp ht)
  exact congrArg Subtype.val hij

theorem finiteSupportPalette_tuples_nonempty (P : Palette k V)
    (hP : P.tuples.Nonempty) : P.finiteSupportPalette.tuples.Nonempty := by
  obtain ⟨t, ht⟩ := hP
  exact ⟨fun j => ⟨t j, P.finite_tuple_mem_support ht j⟩,
    (P.mem_finiteSupportPalette _).mpr ht⟩

theorem finiteTupleSupport_nonempty (P : Palette k V) (hk : 0 < k)
    (hP : P.tuples.Nonempty) : P.finiteTupleSupport.Nonempty := by
  obtain ⟨t, ht⟩ := hP
  exact ⟨t ⟨0, hk⟩, P.finite_tuple_mem_support ht _⟩

noncomputable def toFiniteSupport (P : Palette k V) (hk : 0 < k)
    (hP : P.tuples.Nonempty) : Hom P P.finiteSupportPalette where
  toFun v := if hv : v ∈ P.finiteTupleSupport then ⟨v, hv⟩
    else ⟨(P.finiteTupleSupport_nonempty hk hP).choose,
      (P.finiteTupleSupport_nonempty hk hP).choose_spec⟩
  map_tuple := by
    intro t ht
    apply (P.mem_finiteSupportPalette _).mpr
    convert ht using 1
    funext j
    simp only [Function.comp_apply, P.finite_tuple_mem_support ht j, dite_true]

end Palette

namespace KGraph

variable {k : ℕ} {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

/-- Exactly the `d`-sets contained in an edge; no ambient vertex is removed. -/
def edgeShadow (F : KGraph k V) (d : ℕ) : Finset (Finset V) :=
  F.edges.biUnion fun e => e.powersetCard d

@[simp] theorem mem_edgeShadow (F : KGraph k V) (d : ℕ) (s : Finset V) :
    s ∈ F.edgeShadow d ↔ s.card = d ∧ ∃ e ∈ F.edges, s ⊆ e := by
  simp only [edgeShadow, mem_biUnion, mem_powersetCard]
  constructor
  · rintro ⟨e, he, hsub, hcard⟩
    exact ⟨hcard, e, he, hsub⟩
  · rintro ⟨hcard, e, he, hsub⟩
    exact ⟨e, he, hsub, hcard⟩

theorem edgeShadow_relabel (F : KGraph k V) (e : V ≃ W) (d : ℕ) :
    (F.relabel e).edgeShadow d = (F.edgeShadow d).image (fun s => s.image e) := by
  ext s
  constructor
  · intro hs
    obtain ⟨hc, E, hE, hsub⟩ := (mem_edgeShadow _ _ _).mp hs
    obtain ⟨E₀, hE₀, rfl⟩ := mem_image.mp hE
    let s₀ := s.image e.symm
    have hs₀ : s₀ ∈ F.edgeShadow d := by
      apply (mem_edgeShadow _ _ _).mpr
      refine ⟨?_, E₀, hE₀, ?_⟩
      · exact (card_image_of_injective s e.symm.injective).trans hc
      · simpa only [image_image, e.symm_comp_self, image_id] using image_subset_image hsub (f := e.symm)
    refine mem_image.mpr ⟨s₀, hs₀, ?_⟩
    simp only [s₀, image_image, e.self_comp_symm, image_id]
  · rintro hs
    obtain ⟨s₀, hs₀, rfl⟩ := mem_image.mp hs
    obtain ⟨hc, E, hE, hsub⟩ := (mem_edgeShadow _ _ _).mp hs₀
    exact (mem_edgeShadow _ _ _).mpr ⟨(card_image_of_injective _ e.injective).trans hc,
      E.image e, mem_image.mpr ⟨E, hE, rfl⟩, image_subset_image hsub⟩

theorem card_edgeShadow_relabel (F : KGraph k V) (e : V ≃ W) (d : ℕ) :
    ((F.relabel e).edgeShadow d).card = (F.edgeShadow d).card := by
  rw [edgeShadow_relabel]
  exact card_image_of_injective _ (image_injective e.injective)

theorem facePalette_support_image [LinearOrder V] (F : KGraph k V) (hk : 0 < k) :
    F.facePalette.finiteTupleSupport.image Subtype.val = F.edgeShadow (k - 1) := by
  ext s
  constructor
  · intro hs
    obtain ⟨a, ha, rfl⟩ := mem_image.mp hs
    obtain ⟨t, ht, j, hj⟩ := (Palette.mem_finiteTupleSupport _ _).mp ha
    obtain ⟨e, rfl⟩ := mem_facePalette.mp ht
    exact (mem_edgeShadow _ _ _).mpr ⟨a.property, e.val, e.property,
      by rw [← hj]; exact faceTuple_subset _ _ j⟩
  · intro hs
    obtain ⟨hc, e, he, hsub⟩ := (mem_edgeShadow _ _ _).mp hs
    let a : Face (k - 1) V := ⟨s, hc⟩
    obtain ⟨j, hj⟩ := faceTuple_surjective e (F.uniform _ he) hk a hsub
    exact mem_image.mpr ⟨a, (Palette.mem_finiteTupleSupport _ _).mpr
      ⟨faceTuple e (F.uniform _ he), faceTuple_mem_facePalette F e he, j, hj⟩, rfl⟩

theorem card_facePalette_support [LinearOrder V] (F : KGraph k V) (hk : 0 < k) :
    F.facePalette.finiteTupleSupport.card = (F.edgeShadow (k - 1)).card := by
  rw [← facePalette_support_image F hk]
  exact (card_image_of_injective _ Subtype.val_injective).symm

end KGraph

namespace Palette.ShadowFaceFamily

variable {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]
  [∀ i, DecidableEq (C i)] {k : ℕ}

abbrev Color (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :=
  (FaceFamily.palette F j).finiteTupleSupport

def palette (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) : Palette k (Color F j) :=
  (FaceFamily.palette F j).finiteSupportPalette

omit [∀ i, DecidableEq (C i)] in
theorem palette_rainbow (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    (palette F j).Rainbow := (FaceFamily.palette_rainbow F j).finiteSupportPalette

omit [∀ i, DecidableEq (C i)] in
theorem palette_tuples_nonempty (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (j : FaceFamily.Index F) :
    (palette F j).tuples.Nonempty :=
  (FaceFamily.palette F j).finiteSupportPalette_tuples_nonempty
    (FaceFamily.palette_tuples_nonempty F hF j)

theorem card_color (F : ∀ i, KGraph k (C i)) (hk : 0 < k) (j : FaceFamily.Index F) :
    Fintype.card (Color F j) = ((F j.1).edgeShadow (k - 1)).card := by
  rw [Fintype.card_coe]
  change ((F j.1).relabel j.2).facePalette.finiteTupleSupport.card = _
  rw [KGraph.card_facePalette_support _ hk, KGraph.card_edgeShadow_relabel]

noncomputable def fromFull (F : ∀ i, KGraph k (C i)) (hk : 0 < k)
    (hF : ∀ i, (F i).edges.Nonempty) (j : FaceFamily.Index F) :
    Hom (FaceFamily.palette F j) (palette F j) :=
  (FaceFamily.palette F j).toFiniteSupport hk (FaceFamily.palette_tuples_nonempty F hF j)

def toFull (F : ∀ i, KGraph k (C i)) (j : FaceFamily.Index F) :
    Hom (palette F j) (FaceFamily.palette F j) :=
  (FaceFamily.palette F j).finiteSupportInclusion

theorem directed_density_eq [Fintype ι]
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    DirectedDensity.density (palette F) = DirectedDensity.density (FaceFamily.palette F) := by
  classical
  apply le_antisymm
  · exact DirectedDensity.density_le_of_homs (FaceFamily.palette F) (palette F)
      (FaceFamily.palette_tuples_nonempty F hF) (FaceFamily.palette_rainbow F)
      (palette_tuples_nonempty F hF) (fun j => ⟨j, ⟨toFull F j⟩⟩)
  · exact DirectedDensity.density_le_of_homs (palette F) (FaceFamily.palette F)
      (palette_tuples_nonempty F hF) (palette_rainbow F)
      (FaceFamily.palette_tuples_nonempty F hF) (fun j => ⟨j, ⟨fromFull F (by decide) hF j⟩⟩)

end Palette.ShadowFaceFamily

end SingletonTransfer
