module

public import SingletonTransfer.Regularity.HierarchyFacePalette
public import SingletonTransfer.Regularity.ReducedComplexEmbedding

/-!
# Coherent original relations for arbitrary finite face realizations

The type map may repeat globally. Each realized edge supplies an injective
type map on that edge and one complete profile. Shared actual subfaces read
their own stored labels, so the resulting relations agree exactly with that
profile throughout the edge and its entire boundary.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

namespace PartiteComplex

theorem lowerDomain_congr_on {J : Type u} [DecidableEq J] {W : J → Type v}
    [∀ j, Fintype (W j)]
    (R S : ∀ Y : Finset J, Finset (LocalVertices W Y)) (X : Finset J)
    (h : ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → R Y = S Y) :
    lowerDomain R X = lowerDomain S X := by
  ext x
  rw [mem_lowerDomain, mem_lowerDomain]
  constructor <;> intro hx Y hYX hY hcard
  · rw [← h Y hYX hY hcard]
    exact hx Y hYX hY hcard
  · rw [h Y hYX hY hcard]
    exact hx Y hYX hY hcard

end PartiteComplex

namespace ComplexPartition

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [DecidableEq (Sigma V)] {r : ℕ} {a : ℕ → ℕ}
  {J : Type w} [Fintype J] [LinearOrder J]

def realizationFaceProfile (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    (Y : Finset J) : FacePalette.Profile (faceAlphabet (I := I) r a) :=
  fun Z => labels (preimageWithin τ Y Z.val) Z

def faceRealizationRelations (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (G : KGraph (r + 2) (Sigma V)) (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    (Y : Finset J) : Finset (LocalVertices (fun j => V (τ j)) Y) :=
  let R := pullbackRelations τ (relation P
    (ofFaceProfile ha1 (realizationFaceProfile τ labels Y))) Y
  if Y.card = r + 2 then R.filter (fun x => typedLocalEdge τ x ∈ G.edges) else R

omit [Fintype I] [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem realizationFaceProfile_agrees (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    {E Y : Finset J} {p : FacePalette.Profile (faceAlphabet (I := I) r a)}
    (hp : FacePalette.HasFaceProfile τ labels E p) (hYE : Y ⊆ E)
    (Z : ProperFace (r + 2) I) (hZ : Z.val ⊆ Y.image τ) :
    realizationFaceProfile τ labels Y Z = p Z :=
  hp Z (preimageWithin τ Y Z.val) ((preimageWithin_subset τ Y Z.val).trans hYE)
    (image_preimageWithin τ Y hZ)

omit [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem faceRealizationRelations_eq_pullback (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (G : KGraph (r + 2) (Sigma V)) (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    {E Y : Finset J} (hτ : Set.InjOn τ (↑E : Set J)) (hYE : Y ⊆ E)
    {p : FacePalette.Profile (faceAlphabet (I := I) r a)}
    (hp : FacePalette.HasFaceProfile τ labels E p) :
    faceRealizationRelations P ha1 G τ labels Y =
      pullbackRelations τ
        (withTopRelations (r + 2) (relation P (ofFaceProfile ha1 p))
          (fun X => relation P (ofFaceProfile ha1 p) X ∩ hostRelation G X)) Y := by
  have hYτ := hτ.mono hYE
  have hcard : (Y.image τ).card = Y.card := Finset.card_image_of_injOn hYτ
  have hprofile := relation_ofFaceProfile_congr P ha1
    (realizationFaceProfile τ labels Y) p (Y.image τ)
    (realizationFaceProfile_agrees τ labels hp hYE)
  ext x
  obtain ⟨y, rfl⟩ := pull_surjective (V := V) τ Y hYτ x
  by_cases hY : Y.card = r + 2
  · simp only [faceRealizationRelations, Finset.mem_filter,
      mem_pullbackRelations_pull, withTopRelations, hcard, ite_eq_left hY,
      hprofile, Finset.mem_inter, mem_hostRelation, typedLocalEdge_pull]
  · simp only [faceRealizationRelations,
      mem_pullbackRelations_pull, withTopRelations, hcard, ite_eq_right hY, hprofile]

omit [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem lowerDomain_faceRealizationRelations_eq_pullback
    (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (G : KGraph (r + 2) (Sigma V)) (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    {E Y : Finset J} (hτ : Set.InjOn τ (↑E : Set J)) (hYE : Y ⊆ E)
    {p : FacePalette.Profile (faceAlphabet (I := I) r a)}
    (hp : FacePalette.HasFaceProfile τ labels E p) :
    lowerDomain (faceRealizationRelations P ha1 G τ labels) Y =
      lowerDomain
        (pullbackRelations τ
          (withTopRelations (r + 2) (relation P (ofFaceProfile ha1 p))
            (fun X => relation P (ofFaceProfile ha1 p) X ∩ hostRelation G X))) Y := by
  apply lowerDomain_congr_on
  intro Z hZY _ _
  exact faceRealizationRelations_eq_pullback P ha1 G τ labels hτ (hZY.trans hYE) hp

omit [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem faceRealizationRelations_host (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (G : KGraph (r + 2) (Sigma V)) (τ : J → I)
    (labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a))
    {E : Finset J} (hE : E.card = r + 2)
    {x : LocalVertices (fun j => V (τ j)) E}
    (hx : x ∈ faceRealizationRelations P ha1 G τ labels E) :
    typedLocalEdge τ x ∈ G.edges := by
  rw [faceRealizationRelations, ite_eq_left hE] at hx
  exact (Finset.mem_filter.mp hx).2

omit [LinearOrder I] [Fintype J] [LinearOrder J] in
theorem RealizationAllows.injOn_type {B : FacePalette (r + 2) I (faceAlphabet r a)}
    {τ : J → I} {labels : Finset J → FacePalette.Profile (faceAlphabet (I := I) r a)}
    {E : Finset J} (hE : B.RealizationAllows τ labels E) :
    Set.InjOn τ (↑E : Set J) := by
  obtain ⟨hc, p, hp, _⟩ := hE
  apply Finset.injOn_of_card_image_eq
  exact ((B.graphOfProfile p).uniform _ hp).trans hc.symm

end ComplexPartition
end SingletonTransfer.Regularity
