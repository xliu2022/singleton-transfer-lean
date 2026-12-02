module

public import SingletonTransfer.Regularity.ComplexLabelEdits
public import SingletonTransfer.Regularity.ComplexProfileRestriction
public import SingletonTransfer.Regularity.DecodedLabelEdits

/-!
# Compatible decoding of actual multilayer hierarchies

The decoder of a face reads the complete new profile on that face. The same
decoder is used whenever that face occurs inside a larger one. This defines
an actual old-alphabet hierarchy and a global profile map which commute with
actual vertex assignments. Errors on the face labels control the error of
this explicitly constructed profile map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v w z t

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  {s : ℕ} {a b : ℕ → ℕ}

/-- Equality on a local profile means equality on every selected subface. -/
theorem restrictProfile_eq_iff (p q : Profile I s a) (X : Finset I) :
    restrictProfile p X = restrictProfile q X ↔
      ∀ Y : ↥(completeFaces (I := I) s), Y.val ⊆ X → p Y = q Y := by
  constructor
  · intro h Y hYX
    obtain ⟨Z, rfl⟩ := (exists_liftFace_iff X Y).mpr hYX
    exact Fin.cast_injective (congrArg a (card_liftFace X Z)) (congrFun h Z)
  · intro h
    funext Y
    change Fin.cast (congrArg a (card_liftFace X Y)) (p (liftFace X Y)) =
      Fin.cast (congrArg a (card_liftFace X Y)) (q (liftFace X Y))
    rw [h (liftFace X Y) (liftFace_subset X Y)]

/-- Agreement on a face includes agreement on each smaller local profile. -/
theorem restrictProfile_eq_of_subset {p q : Profile I s a} {X Y : Finset I}
    (hYX : Y ⊆ X) (h : restrictProfile p X = restrictProfile q X) :
    restrictProfile p Y = restrictProfile q Y := by
  apply (restrictProfile_eq_iff p q Y).mpr
  intro Z hZY
  exact (restrictProfile_eq_iff p q X).mp h Z (hZY.trans hYX)

/-- Decode every face from the complete new profile on that same face. -/
def decodeProfile
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (p : Profile I s b) : Profile I s a :=
  fun X => decode X (restrictProfile p X.val)

/-- The decoded face label depends only on its local new profile. -/
theorem decodeProfile_label_eq_of_restrict_eq
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    {p q : Profile I s b} (X : ↥(completeFaces (I := I) s))
    (h : restrictProfile p X.val = restrictProfile q X.val) :
    decodeProfile decode p X = decodeProfile decode q X :=
  congrArg (decode X) h

/-- If two new profiles agree on a shared face, their decoded profiles
agree on that face and all its selected subfaces. -/
theorem decodeProfile_restrict_eq_of_restrict_eq
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    {p q : Profile I s b} (X : Finset I)
    (h : restrictProfile p X = restrictProfile q X) :
    restrictProfile (decodeProfile decode p) X =
      restrictProfile (decodeProfile decode q) X := by
  apply (restrictProfile_eq_iff _ _ X).mpr
  intro Y hYX
  exact decodeProfile_label_eq_of_restrict_eq decode Y
    (restrictProfile_eq_of_subset hYX h)

/-- Apply the same local decoders to the actual labels of a new hierarchy. -/
def Labeling.decode (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card)) :
    Labeling V s a where
  label X x := decode X (ofAssignment (Q.restrict X.val) x)

/-- Every actual assignment commutes with the explicitly defined profile decoder. -/
theorem ofAssignment_decode (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (x : ∀ i, V i) :
    ofAssignment (Q.decode decode) x = decodeProfile decode (ofAssignment Q x) := by
  funext X
  change decode X (ofAssignment (Q.restrict X.val) (LocalVertices.globalRestrict x X.val)) =
    decode X (restrictProfile (ofAssignment Q x) X.val)
  rw [ofAssignment_restrict]

/-- Equal actual local new profiles have equal decoded face labels. -/
theorem Labeling.decode_label_eq_of_local_profile_eq (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (X : ↥(completeFaces (I := I) s)) {x y : LocalVertices V X.val}
    (h : ofAssignment (Q.restrict X.val) x = ofAssignment (Q.restrict X.val) y) :
    (Q.decode decode).label X x = (Q.decode decode).label X y :=
  congrArg (decode X) h

variable [∀ i, Fintype (V i)]

/-- Each actual new global profile lies in its prescribed decoded global profile. -/
theorem fiber_subset_decoded (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (p : Profile I s b) :
    fiber Q p ⊆ fiber (Q.decode decode) (decodeProfile decode p) := by
  intro x hx
  rw [mem_fiber, ofAssignment_decode, (mem_fiber Q p x).mp hx]

/-- Local new cells are contained in the cells of the same global decoder.
The proof uses all their actual shared-subface labels. -/
theorem relation_subset_decoded (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (p : Profile I s b) (X : Finset I) :
    relation Q p X ⊆ relation (Q.decode decode) (decodeProfile decode p) X := by
  intro x hx
  apply (mem_relation _ _ _ _).mpr
  intro Y hYX
  have hy := restrict_mem_relation Q p hYX hx
  have hprofile : ofAssignment (Q.restrict Y.val) (LocalVertices.restrict hYX x) =
      restrictProfile p Y.val := by
    apply (mem_fiber _ _ _).mp
    rw [fiber_restrict_eq_relation]
    exact hy
  change decode Y (ofAssignment (Q.restrict Y.val) (LocalVertices.restrict hYX x)) =
    decode Y (restrictProfile p Y.val)
  rw [hprofile]

/-- The actual lower boundaries respect that same compatible profile map. -/
theorem lowerDomain_subset_decoded (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (p : Profile I s b) (X : Finset I) :
    lowerDomain (relation Q p) X ⊆
      lowerDomain (relation (Q.decode decode) (decodeProfile decode p)) X := by
  intro x hx
  apply (mem_lowerDomain _ _ _).mpr
  intro Y hYX hYpos hYcard
  exact relation_subset_decoded Q decode p Y
    ((mem_lowerDomain _ _ _).mp hx Y hYX hYpos hYcard)

/-- Face errors control the error of the constructed profile decoder,
without assuming the existence of any global transport map. -/
theorem decodedProfile_edit_bound
    (P : Labeling V s a) (Q : Labeling V s b)
    (decode : ∀ X : ↥(completeFaces (I := I) s), Profile X.val s b → Fin (a X.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (herror : ∀ Y, ((changedLabels (P.label Y)
      (fun x => decode Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val)) :
    ((changedLabels (ofAssignment P)
      (fun x => decodeProfile decode (ofAssignment Q x))).card : ℝ) ≤
        (∑ Y, η Y) * Fintype.card (∀ i, V i) := by
  have h := changedProfiles_edit_bound P (Q.decode decode) η herror
  have hfun : ofAssignment (Q.decode decode) =
      fun x => decodeProfile decode (ofAssignment Q x) :=
    funext (ofAssignment_decode Q decode)
  rwa [hfun] at h

/-- The actual compatible profile decoder supplies exactly the transport
error needed to compose two successive colour approximations. -/
theorem decoded_comp_error_bound_of_local_decoders
    (P : Labeling V s a) (Q : Labeling V s b)
    (profileDecoder : ∀ X : ↥(completeFaces (I := I) s),
      Profile X.val s b → Fin (a X.val.card))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hprofile : ∀ Y, ((changedLabels (P.label Y)
      (fun x => profileDecoder Y (ofAssignment (Q.restrict Y.val) x))).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices V Y.val))
    {C : Type w} {D : Type z} {E : Type t}
    (f : (∀ i, V i) → C) (g : (∀ i, V i) → D) (h : (∀ i, V i) → E)
    (decode : Profile I s a → D → C) (decode' : Profile I s b → E → D)
    {ν μ : ℝ}
    (hfirst : ((changedLabels f (fun x => decode (ofAssignment P x) (g x))).card : ℝ) ≤
      ν * Fintype.card (∀ i, V i))
    (hsecond : ((changedLabels g (fun x => decode' (ofAssignment Q x) (h x))).card : ℝ) ≤
      μ * Fintype.card (∀ i, V i)) :
    ((changedLabels f (fun x => decode (decodeProfile profileDecoder (ofAssignment Q x))
      (decode' (ofAssignment Q x) (h x)))).card : ℝ) ≤
        (ν + μ + ∑ Y, η Y) * Fintype.card (∀ i, V i) := by
  have hbase := decodedProfile_edit_bound P Q profileDecoder η hprofile
  simpa only [Finset.inter_univ, Finset.card_univ] using
    decoded_label_comp_error_bound_transport
      (ofAssignment P) (ofAssignment Q) (decodeProfile profileDecoder)
      f g h decode decode' Finset.univ
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hfirst)
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hsecond)
      (by simpa only [Finset.inter_univ, Finset.card_univ] using hbase)

end SingletonTransfer.Regularity.ComplexPartition
