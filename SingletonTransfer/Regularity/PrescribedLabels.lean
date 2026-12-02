module

public import SingletonTransfer.Regularity.UniformCells
public import Mathlib.Data.Fintype.EquivFin

/-!
# Actual finite labels with prescribed fibre sizes

A finite set is identified with the disjoint union of its requested colour
slots. This includes empty colours and an empty underlying space.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {X : Type u} {C : Type v} [Fintype X] [Fintype C]

/-- The label fibres account for every point exactly once. -/
theorem sum_labelCell_card (f : X → C) :
    ∑ c, (labelCell f c).card = Fintype.card X := by
  classical
  simpa [labelCell] using
    Finset.sum_card_fiberwise_eq_card_filter (Finset.univ : Finset X) Finset.univ f

/-- Pairwise disjoint actual cells covering the whole space determine a labelling. -/
theorem exists_label_cells [DecidableEq X] (A : C → Finset X)
    (hdisj : ∀ c d, c ≠ d → Disjoint (A c) (A d))
    (hcover : Finset.univ.biUnion A = Finset.univ) :
    ∃ f : X → C, ∀ c, labelCell f c = A c := by
  have hex (x : X) : ∃ c, x ∈ A c := by
    have hx : x ∈ Finset.univ.biUnion A := by rw [hcover]; exact Finset.mem_univ x
    obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hx
    exact ⟨c, hc⟩
  let f (x : X) := Classical.choose (hex x)
  have hf (x : X) : x ∈ A (f x) := Classical.choose_spec (hex x)
  refine ⟨f, fun c => ?_⟩
  ext x
  rw [mem_labelCell]
  constructor
  · intro hx
    simpa only [hx] using hf x
  · intro hx
    by_contra hne
    exact Finset.disjoint_left.mp (hdisj (f x) c hne) (hf x) hx

/-- The colour slots give an actual colouring with exactly the requested sizes. -/
theorem exists_label_card (n : C → ℕ) (hn : ∑ c, n c = Fintype.card X) :
    ∃ f : X → C, ∀ c, (labelCell f c).card = n c := by
  have hcard : Fintype.card X = Fintype.card (Σ c, Fin (n c)) := by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hn.symm
  let e : X ≃ Σ c, Fin (n c) := Fintype.equivOfCardEq hcard
  let f : X → C := fun x => (e x).1
  refine ⟨f, fun c => ?_⟩
  have hcell : labelCell f c =
      (Finset.univ : Finset (Fin (n c))).image (fun j => e.symm ⟨c, j⟩) := by
    ext x
    simp only [mem_labelCell, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · intro hx
      have hx' : (e x).1 = c := hx
      rcases he : e x with ⟨d, j⟩
      have hd : d = c := by simpa only [he] using hx'
      subst d
      exact ⟨j, by simp only [← he, Equiv.symm_apply_apply]⟩
    · rintro ⟨j, rfl⟩
      simp only [f, Equiv.apply_symm_apply]
  rw [hcell, Finset.card_image_of_injective]
  · exact Finset.card_univ.trans (Fintype.card_fin _)
  · intro i j hij
    exact eq_of_heq (Sigma.mk.inj (e.symm.injective hij)).2

omit [Fintype X] in
/-- Every finite set can be partitioned into specified actual subsets. -/
theorem exists_partition_card [DecidableEq X] (S : Finset X) (n : C → ℕ)
    (hn : ∑ c, n c = S.card) :
    ∃ A : C → Finset X,
      (∀ c, A c ⊆ S) ∧ (∀ c, (A c).card = n c) ∧
      (∀ c d, c ≠ d → Disjoint (A c) (A d)) ∧ Finset.univ.biUnion A = S := by
  obtain ⟨f, hf⟩ := exists_label_card (X := ↥S) n (by simpa using hn)
  let A (c : C) := (labelCell f c).image Subtype.val
  have hA (c : C) : A c ⊆ S := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact y.property
  refine ⟨A, hA, ?_, ?_, ?_⟩
  · intro c
    change ((labelCell f c).image Subtype.val).card = n c
    rw [Finset.card_image_of_injective _ Subtype.val_injective]
    exact hf c
  · intro c d hcd
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
    have hab : a = b := Subtype.ext (hax.trans hbx.symm)
    have hfc := (mem_labelCell f c a).mp ha
    have hfd := (mem_labelCell f d b).mp hb
    exact hcd (hfc.symm.trans (hab ▸ hfd))
  · apply Finset.Subset.antisymm
    · intro x hx
      obtain ⟨c, _, hc⟩ := Finset.mem_biUnion.mp hx
      exact hA c hc
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨f ⟨x, hx⟩, Finset.mem_univ _,
        Finset.mem_image.mpr ⟨⟨x, hx⟩,
          (mem_labelCell f _ _).mpr rfl, rfl⟩⟩

end SingletonTransfer.Regularity
