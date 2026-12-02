module

public import SingletonTransfer.Palette.HigherFaces

/-!
# Actual finite graphs defined by complete typed face rules

Only faces of sizes two through `k-1` are read. An edge is admitted when
one of its injective orderings satisfies the rule; no invariance or
representation assumption is needed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedFaceRule

open Finset

universe u v w z

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {Q : Type u} [DecidableEq Q]
  {V : Type v} [DecidableEq V] {W : Type w} [DecidableEq W]

abbrev Labels (D : Finset Q → Type z) (type : V → Q) :=
  ∀ F : Finset V, D (F.image type)

abbrev EdgeProfile (D : Finset Q → Type z) (t : Fin k → Q) :=
  ∀ J : ProperFace k (Fin k), D (J.val.image t)

abbrev Rule (k : ℕ) (D : Finset Q → Type z) :=
  ∀ t : Fin k → Q, EdgeProfile D t → Prop

def edgeProfile (D : Finset Q → Type z) (type : V → Q) (labels : Labels D type)
    (e : Fin k → V) : EdgeProfile D (type ∘ e) := fun J =>
  (show (J.val.image e).image type = J.val.image (type ∘ e) from image_image) ▸
    labels (J.val.image e)

theorem edgeProfile_heq (D : Finset Q → Type z) (type : V → Q) (labels : Labels D type)
    (e : Fin k → V) (J : ProperFace k (Fin k)) :
    HEq (edgeProfile D type labels e J) (labels (J.val.image e)) :=
  eqRec_heq _ _

theorem edgeProfile_map_heq (D : Finset Q → Type z)
    (type : V → Q) (sourceType : W → Q)
    (labels : Labels D type) (cells : Labels D sourceType)
    (f : W ↪ V)
    (hcells : ∀ (F : Finset W), 2 ≤ F.card → HEq (labels (F.image f)) (cells F))
    (e : Fin k ↪ W) :
    HEq (edgeProfile D type labels (f ∘ e)) (edgeProfile D sourceType cells e) := by
  have hpoint (J : ProperFace k (Fin k)) :
      HEq (edgeProfile D type labels (f ∘ e) J) (edgeProfile D sourceType cells e J) := by
    apply (edgeProfile_heq D type labels (f ∘ e) J).trans
    have he : J.val.image (f ∘ e) = (J.val.image e).image f := image_image.symm
    have hc : 2 ≤ (J.val.image e).card := by
      rw [card_image_of_injective _ e.injective]
      exact J.property.1
    have hleft : HEq (labels (J.val.image (f ∘ e))) (labels ((J.val.image e).image f)) := by
      have hcongr (A B : Finset V) (h : A = B) : HEq (labels A) (labels B) := by
        subst B
        rfl
      exact hcongr _ _ he
    exact hleft.trans ((hcells _ hc).trans (edgeProfile_heq D sourceType cells e J).symm)
  apply Function.hfunext rfl
  intro J J' hJ
  have h : J = J' := eq_of_heq hJ
  subst J'
  exact hpoint J

def Admits (D : Finset Q → Type z) (R : Rule k D)
    (type : V → Q) (labels : Labels D type) (E : Finset V) : Prop :=
  ∃ e : Fin k ↪ V, univ.image e = E ∧ R (type ∘ e) (edgeProfile D type labels e)

def graph [Fintype V] (D : Finset Q → Type z) (R : Rule k D)
    (type : V → Q) (labels : Labels D type) : KGraph k V where
  edges := (univ.filter fun E : Face k V => Admits D R type labels E.val).image Subtype.val
  uniform := by
    intro E hE
    obtain ⟨e, _, rfl⟩ := mem_image.mp hE
    exact e.property

theorem mem_graph [Fintype V] (D : Finset Q → Type z) (R : Rule k D)
    (type : V → Q) (labels : Labels D type) (E : Finset V) :
    E ∈ (graph D R type labels).edges ↔ Admits D R type labels E := by
  classical
  constructor
  · intro h
    obtain ⟨e, he, rfl⟩ := mem_image.mp h
    exact (mem_filter.mp he).2
  · intro h
    obtain ⟨e, he, hR⟩ := h
    have hc : E.card = k := by
      rw [← he, card_image_of_injective _ e.injective, card_univ, Fintype.card_fin]
    exact mem_image.mpr ⟨⟨E, hc⟩, mem_filter.mpr ⟨mem_univ _, ⟨e, he, hR⟩⟩, rfl⟩

theorem Admits.map (D : Finset Q → Type z) (R : Rule k D)
    (type : V → Q) (sourceType : W → Q)
    (labels : Labels D type) (cells : Labels D sourceType)
    (f : W ↪ V) (htype : type ∘ f = sourceType)
    (hcells : ∀ (F : Finset W), 2 ≤ F.card → HEq (labels (F.image f)) (cells F))
    {E : Finset W} (hE : Admits D R sourceType cells E) :
    Admits D R type labels (E.image f) := by
  obtain ⟨e, he, hR⟩ := hE
  refine ⟨e.trans f, ?_, ?_⟩
  · rw [← he, image_image]
    rfl
  · have ht : type ∘ f ∘ e = sourceType ∘ e := congrArg (fun g : W → Q => g ∘ e) htype
    have hp := edgeProfile_map_heq D type sourceType labels cells f hcells e
    change R (type ∘ f ∘ e) (edgeProfile D type labels (f ∘ e))
    have transport (t₁ t₂ : Fin k → Q) (p₁ : EdgeProfile D t₁) (p₂ : EdgeProfile D t₂)
        (h : t₁ = t₂) (hp : HEq p₁ p₂) : R t₁ p₁ = R t₂ p₂ := by
      subst t₂
      cases hp
      rfl
    exact Eq.mpr (transport _ _ _ _ ht hp) hR

end SingletonTransfer.TypedFaceRule
