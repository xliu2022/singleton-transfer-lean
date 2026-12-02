module

public import SingletonTransfer.Regularity.ParentColourSource
public import SingletonTransfer.Regularity.ParentHierarchyRegularity
public import SingletonTransfer.Regularity.UnaryHierarchyBase
public import SingletonTransfer.Regularity.RegularizeLabels
public import SingletonTransfer.Regularity.CommonFaceTestCounts

/-!
# Source regularity after absorbing actual unary colours into child classes

Monochromatic child classes lie wholly inside one actual old unary-profile
relation on every crossing face. Thus old source regularity slices to the
whole child product and is recentered at its actual new density. The same
total source uses a constant colour on parent-collision faces.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} {J : Type w} [Fintype I] [Fintype J]
  {V : I → Type v} {W : J → Type v} {a : ℕ → ℕ}

local instance unaryParentSourceDecEqI : DecidableEq I := Classical.decEq _
local instance unaryParentSourceDecEqJ : DecidableEq J := Classical.decEq _

/-- Actual monochromatic coordinates make the pulled-back unary hierarchy
constant on each selected child face. -/
theorem unary_parentPullback_label_of_monochromatic
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (ℓ : J → Fin (a 1))
    (hmono : ∀ j x, P.unaryColour (τ j) (ι j x) = ℓ j)
    (d : Profile J 1 a) (Y : ↥(completeFaces (I := J) 1))
    (x : LocalVertices W Y.val) :
    (P.parentPullback τ ι d).label Y x = unaryProfile ℓ Y := by
  apply Fin.ext
  rw [unary_parentPullback_label_value P τ ι d Y x
    ⟨unaryIndex Y, unaryIndex_mem Y⟩, hmono]
  rfl

variable [∀ i, Fintype (V i)] [∀ j, Fintype (W j)]

omit [∀ i, Fintype (V i)] in
/-- The actual monochromatic child profile contains every assignment on
every child index set, including sets with repeated parent types. -/
theorem relation_unary_parentPullback_eq_univ
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (ℓ : J → Fin (a 1))
    (hmono : ∀ j x, P.unaryColour (τ j) (ι j x) = ℓ j)
    (d : Profile J 1 a) (X : Finset J) :
    relation (P.parentPullback τ ι d) (unaryProfile ℓ) X = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro x
  apply (mem_relation _ _ _ _).mpr
  intro Y hYX
  exact unary_parentPullback_label_of_monochromatic P τ ι ℓ hmono d Y
    (restrict hYX x)

/-- On a crossing face the whole actual child box lies in its explicit
old unary-profile relation. -/
theorem parentEmbedding_mem_unary_relation
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (ℓ : J → Fin (a 1))
    (hmono : ∀ j x, P.unaryColour (τ j) (ι j x) = ℓ j)
    (p₀ : Profile I 1 a) (X : Finset J)
    (hX : Set.InjOn τ (↑X : Set J)) (x : LocalVertices W X) :
    parentEmbedding τ ι X hX x ∈
      relation P (profileOnParent τ X hX (unaryProfile ℓ) p₀) (X.image τ) := by
  have he := relation_parentPullback_arbitrary_profile P τ ι (unaryProfile ℓ)
    (unaryProfile ℓ) p₀ X hX
  rw [relation_unary_parentPullback_eq_univ P τ ι ℓ hmono] at he
  have hx : x ∈ Finset.univ.filter (fun y => parentEmbedding τ ι X hX y ∈
      relation P (profileOnParent τ X hX (unaryProfile ℓ) p₀) (X.image τ)) := by
    rw [← he]
    exact Finset.mem_univ x
  exact (Finset.mem_filter.mp hx).2

variable [LinearOrder I] [LinearOrder J] {k c q : ℕ}

/-- Source regularity on the old unary cells becomes regularity on the
whole crossing child face, at its own actual density. -/
theorem regularOn_parentColourPullback_crossing_unary
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (ℓ : J → Fin (a 1))
    (hmono : ∀ j x, P.unaryColour (τ j) (ι j x) = ℓ j)
    (p₀ : Profile I 1 a)
    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    (e : Face k J) (hX : Set.InjOn τ (↑e.val : Set J)) (hk : 2 ≤ k)
    (hq : 0 < q) (j : Fin c) {δ α : ℝ}
    (hreg : RegularOn
      ((relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀)
        (e.val.image τ)).filter (fun x => g (imageFace τ e hX) x = j))
      (relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀) (e.val.image τ))
      (FaceTest q (imageFace τ e hX))
      (relativeDensity
        ((relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀)
          (e.val.image τ)).filter (fun x => g (imageFace τ e hX) x = j))
        (relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀)
          (e.val.image τ))) δ)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hδα : δ ≤ α)
    (hvolume : α *
      ((relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀)
        (e.val.image τ)).card : ℝ) ≤ Fintype.card (LocalVertices W e.val)) :
    RegularOn (labelCell (parentColourPullback τ ι g c₀ e) j) Finset.univ
      (FaceTest q e)
      (relativeDensity (labelCell (parentColourPullback τ ι g c₀ e) j) Finset.univ)
      (max (δ / α) (2 * δ)) := by
  have hsub : Finset.univ.image (parentEmbedding τ ι e.val hX) ⊆
      relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀)
        (e.val.image τ) := by
    intro x hx
    obtain ⟨y, _, rfl⟩ := Finset.mem_image.mp hx
    exact parentEmbedding_mem_unary_relation P τ ι ℓ hmono p₀ e.val hX y
  have hpre :
      (Finset.univ.filter fun x => parentEmbedding τ ι e.val hX x ∈
        (relation P (profileOnParent τ e.val hX (unaryProfile ℓ) p₀)
          (e.val.image τ)).filter (fun y => g (imageFace τ e hX) y = j)) =
      labelCell (parentColourPullback τ ι g c₀ e) j := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell,
      parentEmbedding_mem_unary_relation P τ ι ℓ hmono p₀ e.val hX x,
      parentColourPullback_crossing τ ι g c₀ e hX x]
  have h := hreg.preimage_embedding_slice_at_density
    (parentEmbedding τ ι e.val hX)
    (fun (B : Finset (LocalVertices W e.val)) (hB : FaceTest q e B) =>
      FaceTest.image_parentEmbedding τ ι hk e hX hB)
    hsub hδ hα (by simpa only [Finset.card_univ] using hvolume)
    ((faceTest_one_univ (by omega) e).mono_count (by omega) hq) hδα
  rwa [hpre] at h

/-- The single total child source is regular on every face. Crossing faces
use the actual old unary relation; collision faces use the same prescribed
constant colour. -/
theorem regularOn_parentColourPullback_unary
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (ℓ : J → Fin (a 1))
    (hmono : ∀ j x, P.unaryColour (τ j) (ι j x) = ℓ j)
    (p₀ : Profile I 1 a)
    (g : ∀ e : Face k I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    (hk : 2 ≤ k) (hq : 0 < q) {δ α ε : ℝ}
    (hreg : ∀ (e : Face k I) (p : Profile I 1 a) (j : Fin c),
      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
        (relation P p e.val) (FaceTest q e)
        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
          (relation P p e.val)) δ)
    (hδ : 0 ≤ δ) (hα : 0 < α) (hδα : δ ≤ α) (hε : 0 < ε)
    (hbudget : max (δ / α) (2 * δ) ≤ ε)
    (hvolume : ∀ (e : Face k J) (_hX : Set.InjOn τ (↑e.val : Set J))
      (p : Profile I 1 a), α * ((relation P p (e.val.image τ)).card : ℝ) ≤
        Fintype.card (LocalVertices W e.val)) :
    ∀ (e : Face k J) (j : Fin c),
      RegularOn (labelCell (parentColourPullback τ ι g c₀ e) j) Finset.univ
        (FaceTest q e)
        (relativeDensity (labelCell (parentColourPullback τ ι g c₀ e) j) Finset.univ) ε := by
  intro e j
  by_cases hX : Set.InjOn τ (↑e.val : Set J)
  · exact (regularOn_parentColourPullback_crossing_unary P τ ι ℓ hmono p₀ g c₀
      e hX hk hq j
      (hreg (imageFace τ e hX)
        (profileOnParent τ e.val hX (unaryProfile ℓ) p₀) j)
      hδ hα hδα (hvolume e hX _)).mono_error hbudget
  · have hc := RegularLabels.regularOn_of_constant _ c₀ (Ω := Finset.univ)
      (fun x _ => parentColourPullback_collision τ ι g c₀ e hX x)
      j (FaceTest q e) hε
    convert hc using 1
    unfold relativeDensity
    congr 1
    apply congrArg (fun E : Finset (LocalVertices W e.val) => (E.card : ℝ))
    ext x
    simp only [Finset.mem_inter]

end SingletonTransfer.Regularity.ComplexPartition
