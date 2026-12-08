module

public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Logic.Equiv.Basic
public import Mathlib.Tactic

/-!
# Finite involutions moving a prescribed set to fresh auxiliary vertices

The construction works on every type with decidable equality. A bijection
between two disjoint finite sets is extended by swapping its matched pairs
and fixing every other point. Its moved-point set is exactly the union of
the two finite sets. An infinite auxiliary set supplies the required fresh
vertices after removing any prescribed finite exclusions.

The resulting permutations fix protected faces pointwise. They send every
face supported in `e ∪ D` into `e ∪ A`, preserving its distinction from `e`.
These are actual finite relabelings and contain no probabilistic premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

universe u
variable {α : Type u} [DecidableEq α]

def finiteSwapFun (D W : Finset α) (e : ↥D ≃ ↥W) (x : α) : α :=
  if hx : x ∈ D then e ⟨x, hx⟩
  else if hx : x ∈ W then e.symm ⟨x, hx⟩
  else x

private theorem finiteSwapFun_left (D W : Finset α) (e : ↥D ≃ ↥W)
    {x : α} (hx : x ∈ D) : finiteSwapFun D W e x = (e ⟨x, hx⟩ : α) := by
  simp only [finiteSwapFun, dite_eq_left hx]

private theorem finiteSwapFun_right (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) {x : α} (hx : x ∈ W) :
    finiteSwapFun D W e x = (e.symm ⟨x, hx⟩ : α) := by
  have hn : x ∉ D := fun h => Finset.disjoint_left.mp hDW h hx
  simp only [finiteSwapFun, dite_eq_right hn, dite_eq_left hx]

private theorem finiteSwapFun_outside (D W : Finset α) (e : ↥D ≃ ↥W)
    {x : α} (hx : x ∉ D ∪ W) : finiteSwapFun D W e x = x := by
  have hD : x ∉ D := fun h => hx (Finset.mem_union_left W h)
  have hW : x ∉ W := fun h => hx (Finset.mem_union_right D h)
  simp only [finiteSwapFun, dite_eq_right hD, dite_eq_right hW]

theorem finiteSwapFun_involutive (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) : Function.Involutive (finiteSwapFun D W e) := by
  intro x
  by_cases hD : x ∈ D
  · rw [finiteSwapFun_left D W e hD,
      finiteSwapFun_right D W hDW e (e ⟨x, hD⟩).property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨x, hD⟩)
  · by_cases hW : x ∈ W
    · rw [finiteSwapFun_right D W hDW e hW,
        finiteSwapFun_left D W e (e.symm ⟨x, hW⟩).property]
      exact congrArg Subtype.val (e.apply_symm_apply ⟨x, hW⟩)
    · have hout : x ∉ D ∪ W := by simpa only [Finset.mem_union, not_or] using ⟨hD, hW⟩
      rw [finiteSwapFun_outside D W e hout, finiteSwapFun_outside D W e hout]

/-- Pairwise swap a finite bijection and fix its complement. -/
def disjointFinsetSwap (D W : Finset α) (hDW : Disjoint D W) (e : ↥D ≃ ↥W) :
    Equiv.Perm α :=
  (finiteSwapFun_involutive D W hDW e).toPerm (finiteSwapFun D W e)

theorem disjointFinsetSwap_involutive (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) : Function.Involutive (disjointFinsetSwap D W hDW e) :=
  finiteSwapFun_involutive D W hDW e

@[simp] theorem disjointFinsetSwap_symm (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) : (disjointFinsetSwap D W hDW e).symm = disjointFinsetSwap D W hDW e := rfl

theorem disjointFinsetSwap_left (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) {x : α} (hx : x ∈ D) :
    disjointFinsetSwap D W hDW e x = (e ⟨x, hx⟩ : α) := finiteSwapFun_left D W e hx

theorem disjointFinsetSwap_right (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) {x : α} (hx : x ∈ W) :
    disjointFinsetSwap D W hDW e x = (e.symm ⟨x, hx⟩ : α) :=
  finiteSwapFun_right D W hDW e hx

theorem disjointFinsetSwap_fixed (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) {x : α} (hx : x ∉ D ∪ W) :
    disjointFinsetSwap D W hDW e x = x := finiteSwapFun_outside D W e hx

theorem disjointFinsetSwap_mem_right (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) {x : α} (hx : x ∈ D) : disjointFinsetSwap D W hDW e x ∈ W := by
  rw [disjointFinsetSwap_left D W hDW e hx]
  exact (e ⟨x, hx⟩).property

theorem disjointFinsetSwap_mem_left (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) {x : α} (hx : x ∈ W) : disjointFinsetSwap D W hDW e x ∈ D := by
  rw [disjointFinsetSwap_right D W hDW e hx]
  exact (e.symm ⟨x, hx⟩).property

theorem disjointFinsetSwap_image_left (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) : D.image (disjointFinsetSwap D W hDW e) = W := by
  ext y
  constructor
  · rintro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact disjointFinsetSwap_mem_right D W hDW e hx
  · intro hy
    refine Finset.mem_image.mpr ⟨e.symm ⟨y, hy⟩, (e.symm ⟨y, hy⟩).property, ?_⟩
    rw [disjointFinsetSwap_left D W hDW e (e.symm ⟨y, hy⟩).property]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)

theorem disjointFinsetSwap_image_right (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) : W.image (disjointFinsetSwap D W hDW e) = D := by
  ext y
  constructor
  · rintro h
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp h
    exact disjointFinsetSwap_mem_left D W hDW e hx
  · intro hy
    refine Finset.mem_image.mpr ⟨e ⟨y, hy⟩, (e ⟨y, hy⟩).property, ?_⟩
    rw [disjointFinsetSwap_right D W hDW e (e ⟨y, hy⟩).property]
    exact congrArg Subtype.val (e.symm_apply_apply ⟨y, hy⟩)

/-- Exact support, valid on infinite as well as finite ambient types. -/
theorem disjointFinsetSwap_movedPoints (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) :
    {x | disjointFinsetSwap D W hDW e x ≠ x} = (D ∪ W : Finset α) := by
  ext x
  constructor
  · intro hx
    by_contra hout
    exact hx (disjointFinsetSwap_fixed D W hDW e hout)
  · intro hx heq
    rcases Finset.mem_union.mp hx with hD | hW
    · have h := disjointFinsetSwap_mem_right D W hDW e hD
      rw [heq] at h
      exact Finset.disjoint_left.mp hDW hD h
    · have h := disjointFinsetSwap_mem_left D W hDW e hW
      rw [heq] at h
      exact Finset.disjoint_left.mp hDW h hW

theorem disjointFinsetSwap_finite_movedPoints (D W : Finset α) (hDW : Disjoint D W)
    (e : ↥D ≃ ↥W) : {x | disjointFinsetSwap D W hDW e x ≠ x}.Finite := by
  rw [disjointFinsetSwap_movedPoints]
  exact (D ∪ W).finite_toSet

/-- Move any finite set to fresh auxiliary vertices and protect two finite sets.
The fresh set also avoids D internally, so no disjointness of D and A is needed.
Fixing B requires and explicitly uses the displayed disjointness hypothesis. -/
theorem exists_finiteFreshPermutation (A : Set α) (hA : A.Infinite)
    (D E B : Finset α) (hDE : Disjoint D E) (hDB : Disjoint D B) :
    ∃ (W : Finset α) (g : Equiv.Perm α),
      (W : Set α) ⊆ A \ (E ∪ B : Finset α) ∧
      Disjoint D W ∧ W.card = D.card ∧ Function.Involutive g ∧
      D.image g = W ∧ W.image g = D ∧
      (∀ x ∈ E ∪ B, g x = x) ∧
      (∀ x, x ∉ D ∪ W → g x = x) ∧
      {x | g x ≠ x} = (D ∪ W : Finset α) := by
  obtain ⟨W, hW, hcard⟩ :=
    (hA.sdiff (D ∪ (E ∪ B)).finite_toSet).exists_subset_card_eq D.card
  have hDW : Disjoint D W := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (hW hy).2 (Finset.mem_union_left _ hx)
  have hWfresh : (W : Set α) ⊆ A \ (E ∪ B : Finset α) := by
    intro x hx
    exact ⟨(hW hx).1, fun h => (hW hx).2 (Finset.mem_union_right _ h)⟩
  let e : ↥D ≃ ↥W := Fintype.equivOfCardEq (by simpa only [Fintype.card_coe] using hcard.symm)
  let g := disjointFinsetSwap D W hDW e
  refine ⟨W, g, hWfresh, hDW, hcard, disjointFinsetSwap_involutive D W hDW e,
    disjointFinsetSwap_image_left D W hDW e, disjointFinsetSwap_image_right D W hDW e,
    ?_, fun x hx => disjointFinsetSwap_fixed D W hDW e hx,
    disjointFinsetSwap_movedPoints D W hDW e⟩
  intro x hx
  apply disjointFinsetSwap_fixed D W hDW e
  intro hout
  rcases Finset.mem_union.mp hout with hD | hWx
  · exact Finset.disjoint_left.mp (Finset.disjoint_union_right.mpr ⟨hDE, hDB⟩) hD hx
  · exact (hWfresh hWx).2 hx

/-- Pointwise fixing a face fixes its actual finite image. -/
theorem finiteFresh_image_eq_self (g : Equiv.Perm α) (e : Finset α)
    (hfix : ∀ x ∈ e, g x = x) : e.image g = e := by
  calc
    e.image g = e.image id := Finset.image_congr fun x hx => hfix x hx
    _ = e := Finset.image_id

/-- A permutation fixing the protected face cannot send a different face to it. -/
theorem finiteFresh_image_ne (g : Equiv.Perm α) (e f : Finset α)
    (hfix : ∀ x ∈ e, g x = x) (hne : f ≠ e) : f.image g ≠ e := by
  intro h
  apply hne
  apply Finset.image_injective g.injective
  exact h.trans (finiteFresh_image_eq_self g e hfix).symm

/-- The exact finite support containment before forgetting the chosen fresh set. -/
theorem finiteFresh_image_subset_union (g : Equiv.Perm α) (D W e f : Finset α)
    (himage : D.image g = W) (hfix : ∀ x ∈ e, g x = x) (hf : f ⊆ e ∪ D) :
    f.image g ⊆ e ∪ W := by
  intro y hy
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
  rcases Finset.mem_union.mp (hf hx) with he | hD
  · rw [hfix x he]
    exact Finset.mem_union_left _ he
  · apply Finset.mem_union_right
    rw [← himage]
    exact Finset.mem_image.mpr ⟨x, hD, rfl⟩

/-- Every relabeled finite coordinate is supported in the protected face and auxiliaries. -/
theorem finiteFresh_image_subset_union_aux (g : Equiv.Perm α) (D W e f : Finset α)
    (A : Set α) (hW : (W : Set α) ⊆ A) (himage : D.image g = W)
    (hfix : ∀ x ∈ e, g x = x) (hf : f ⊆ e ∪ D) :
    (f.image g : Set α) ⊆ (e : Set α) ∪ A := by
  intro x hx
  rcases Finset.mem_union.mp (finiteFresh_image_subset_union g D W e f himage hfix hf hx)
    with he | hw
  · exact Or.inl he
  · exact Or.inr (hW hw)

/-- A different face of the same cardinality has a genuinely auxiliary image point. -/
theorem finiteFresh_image_meets_aux (g : Equiv.Perm α) (D W e f : Finset α)
    (A : Set α) (hW : (W : Set α) ⊆ A) (himage : D.image g = W)
    (hmove : f \ e ⊆ D) (hcard : f.card = e.card) (hne : f ≠ e) :
    ∃ x ∈ f.image g, x ∈ A := by
  have hnsub : ¬ f ⊆ e := fun h => hne (Finset.eq_of_subset_of_card_le h hcard.ge)
  obtain ⟨x, hxf, hxe⟩ := Finset.not_subset.mp hnsub
  have hxD := hmove (Finset.mem_sdiff.mpr ⟨hxf, hxe⟩)
  have hxW : g x ∈ W := by
    rw [← himage]
    exact Finset.mem_image.mpr ⟨x, hxD, rfl⟩
  exact ⟨g x, Finset.mem_image.mpr ⟨x, hxf, rfl⟩, hW hxW⟩

/-- If the old face lies in a main set disjoint from the auxiliaries, its
new main-set intersection is exactly its old protected intersection. -/
theorem finiteFresh_image_inter_main (g : Equiv.Perm α) (D W e f : Finset α)
    (A main : Set α) (hW : (W : Set α) ⊆ A) (hmainA : Disjoint main A)
    (himage : D.image g = W) (hfix : ∀ x ∈ e, g x = x)
    (hf : (f : Set α) ⊆ main) (hmove : f \ e ⊆ D) :
    (f.image g : Set α) ∩ main = (f ∩ e : Finset α) := by
  ext x
  constructor
  · rintro ⟨hx, hxm⟩
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    by_cases hye : y ∈ e
    · rw [hfix y hye]
      exact Finset.mem_inter.mpr ⟨hy, hye⟩
    · have hyD := hmove (Finset.mem_sdiff.mpr ⟨hy, hye⟩)
      have hyW : g y ∈ W := by
        rw [← himage]
        exact Finset.mem_image.mpr ⟨y, hyD, rfl⟩
      exact (Set.disjoint_left.mp hmainA hxm (hW hyW)).elim
  · intro hx
    obtain ⟨hxf, hxe⟩ := Finset.mem_inter.mp hx
    exact ⟨Finset.mem_image.mpr ⟨x, hxf, hfix x hxe⟩, hf hxf⟩

/-- Direct finite-family form of the freshening step. The moved set is
constructed from the union of the actual input supports outside e. The
construction allows that union to contain old auxiliary vertices. -/
theorem exists_finiteFreshPermutation_for_faces (A : Set α) (hA : A.Infinite)
    (e : Finset α) (J : Finset (Finset α)) :
    ∃ g : Equiv.Perm α, Function.Involutive g ∧ {x | g x ≠ x}.Finite ∧
      (∀ x ∈ e, g x = x) ∧ e.image g = e ∧
      ∀ f ∈ J,
        ((f.image g : Set α) ⊆ (e : Set α) ∪ A) ∧
        (f ≠ e → f.image g ≠ e) ∧
        (f.card = e.card → f ≠ e → ∃ x ∈ f.image g, x ∈ A) := by
  let D : Finset α := J.biUnion id \ e
  have hDe : Disjoint D e := by
    apply Finset.disjoint_left.mpr
    intro x hx he
    exact (Finset.mem_sdiff.mp hx).2 he
  obtain ⟨W, g, hW, _, _, hinv, himage, _, hfix, _, hsupport⟩ :=
    exists_finiteFreshPermutation A hA D e ∅ hDe (by simp)
  have hfixed : ∀ x ∈ e, g x = x := fun x hx => hfix x (Finset.mem_union_left _ hx)
  have hWA : (W : Set α) ⊆ A := fun _ hx => (hW hx).1
  refine ⟨g, hinv, ?_, hfixed, finiteFresh_image_eq_self g e hfixed, ?_⟩
  · rw [hsupport]
    exact (D ∪ W).finite_toSet
  · intro f hf
    have hmove : f \ e ⊆ D := by
      intro x hx
      obtain ⟨hxf, hxe⟩ := Finset.mem_sdiff.mp hx
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_biUnion.mpr ⟨f, hf, hxf⟩, hxe⟩
    have hsub : f ⊆ e ∪ D := by
      intro x hx
      by_cases hxe : x ∈ e
      · exact Finset.mem_union_left _ hxe
      · exact Finset.mem_union_right _ (hmove (Finset.mem_sdiff.mpr ⟨hx, hxe⟩))
    exact ⟨finiteFresh_image_subset_union_aux g D W e f A hWA himage hfixed hsub,
      finiteFresh_image_ne g e f hfixed,
      fun hc hn => finiteFresh_image_meets_aux g D W e f A hWA himage hmove hc hn⟩

end SingletonTransfer.Structure
