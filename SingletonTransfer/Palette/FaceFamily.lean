module

public import SingletonTransfer.Palette.FaceColouring
public import SingletonTransfer.Palette.Forbidden
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Nat.Choose.Basic

/-!
# The finite family of all ordered face palettes

A bijection of a forbidden graph's full vertex type with `Fin n` records a
vertex order. Its face palette retains all `(k-1)`-sets, including those that
belong to no edge. Deficiency is exactly the absence of a face colouring in
every vertex order.
-/

@[expose] public section

namespace SingletonTransfer.Palette.FaceFamily

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v} [∀ i, Fintype (C i)]

/-- Every ordering of every input graph is explicitly enumerated. -/
abbrev Index (_F : ∀ i, KGraph k (C i)) := Σ i, C i ≃ Fin (Fintype.card (C i))

instance [Fintype ι] [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i)) :
    Fintype (Index F) := inferInstanceAs (Fintype (Σ i, C i ≃ Fin (Fintype.card (C i))))

instance [DecidableEq ι] [∀ i, DecidableEq (C i)] (F : ∀ i, KGraph k (C i)) :
    DecidableEq (Index F) := inferInstanceAs (DecidableEq (Σ i, C i ≃ Fin (Fintype.card (C i))))

instance [Nonempty ι] (F : ∀ i, KGraph k (C i)) : Nonempty (Index F) := by
  classical
  let i : ι := Classical.choice inferInstance
  exact ⟨⟨i, Fintype.equivFin (C i)⟩⟩

abbrev Color (F : ∀ i, KGraph k (C i)) (j : Index F) :=
  Face (k - 1) (Fin (Fintype.card (C j.1)))

/-- The actual palette attached to an input graph in one specified order. -/
def palette (F : ∀ i, KGraph k (C i)) (j : Index F) : Palette k (Color F j) :=
  ((F j.1).relabel j.2).facePalette

theorem palette_rainbow (F : ∀ i, KGraph k (C i)) (j : Index F) :
    (palette F j).Rainbow := KGraph.facePalette_rainbow _

theorem palette_tuples_nonempty (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (j : Index F) : (palette F j).tuples.Nonempty := by
  apply KGraph.facePalette_tuples_nonempty
  simpa only [KGraph.relabel, Finset.image_nonempty] using hF j.1

/-- The exact colour count includes all faces, not only edge-faces. -/
theorem card_color (F : ∀ i, KGraph k (C i)) (j : Index F) :
    Fintype.card (Color F j) = (Fintype.card (C j.1)).choose (k - 1) := by
  rw [Face.card, Fintype.card_fin]

theorem card_color_le (F : ∀ i, KGraph k (C i)) {h : ℕ}
    (hsize : ∀ i, Fintype.card (C i) ≤ h) (j : Index F) :
    Fintype.card (Color F j) ≤ h.choose (k - 1) := by
  rw [card_color]
  exact Nat.choose_le_choose _ (hsize j.1)

/-- Deficiency for this finite family excludes every encoded vertex order. -/
theorem deficient_iff_no_colouring (F : ∀ i, KGraph k (C i))
    {D : Type w} (P : Palette k D) :
    Deficient (palette F) P ↔
      ∀ i (e : C i ≃ Fin (Fintype.card (C i))),
        ¬ Nonempty (KGraph.FaceColouring ((F i).relabel e) P) := by
  constructor
  · intro h i e
    exact h ⟨i, e⟩
  · intro h j
    exact h j.1 j.2

/-- An arbitrary finite vertex order is represented by its increasing
bijection to `Fin n`. -/
theorem exists_index_of_colouring (F : ∀ i, KGraph k (C i)) (i : ι)
    [LinearOrder (C i)] {D : Type w} {P : Palette k D}
    (χ : KGraph.FaceColouring (F i) P) :
    ∃ j : Index F, Nonempty (Hom (palette F j) P) := by
  let e : C i ≃o Fin (Fintype.card (C i)) :=
    (Fintype.orderIsoFinOfCardEq (C i) rfl).symm
  exact ⟨⟨i, e.toEquiv⟩, ⟨χ.relabel e⟩⟩

theorem not_colouring_of_deficient (F : ∀ i, KGraph k (C i))
    {D : Type w} {P : Palette k D} (hP : Deficient (palette F) P)
    (i : ι) [LinearOrder (C i)] : ¬ Nonempty (KGraph.FaceColouring (F i) P) := by
  rintro ⟨χ⟩
  obtain ⟨j, hj⟩ := exists_index_of_colouring F i χ
  exact hP j hj

/-- Conversely every bijection used by the enumeration is the increasing
bijection for a linear order pulled back to the original vertex type. -/
theorem deficient_iff_no_colouring_any_order (F : ∀ i, KGraph k (C i))
    {D : Type w} (P : Palette k D) :
    Deficient (palette F) P ↔
      ∀ i (o : LinearOrder (C i)),
        letI : LinearOrder (C i) := o
        ¬ Nonempty (KGraph.FaceColouring (F i) P) := by
  constructor
  · intro h i o
    let : LinearOrder (C i) := o
    exact not_colouring_of_deficient F h i
  · intro h
    apply (deficient_iff_no_colouring F P).mpr
    intro i e hχ
    let o : LinearOrder (C i) := LinearOrder.lift' e e.injective
    let : LinearOrder (C i) := o
    let eo : C i ≃o Fin (Fintype.card (C i)) :=
      { toEquiv := e
        map_rel_iff' := by intro x y; rfl }
    exact h i o ((KGraph.faceColouring_relabel_iff (F i) P eo).mp hχ)

end SingletonTransfer.Palette.FaceFamily
