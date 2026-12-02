module

public import SingletonTransfer.Palette.HigherFaces
public import SingletonTransfer.Regularity.ComplexProfiles

/-!
# Complete hierarchy profiles as proper-face palette profiles

The unique unary labels carry no information. Removing them gives an
actual equivalence with the palette profile on all ranks from two to the
last lower rank. Local cells retain precisely the same vertex assignments.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {r : ℕ} {a : ℕ → ℕ}

abbrev faceAlphabet (r : ℕ) (a : ℕ → ℕ) (J : ProperFace (r + 2) I) :=
  Fin (a J.val.card)

def toFaceProfile (p : Profile I (r + 1) a) :
    FacePalette.Profile (faceAlphabet (I := I) r a) :=
  fun J => p ⟨J.val, (mem_completeFaces _ _).mpr ⟨by omega, by omega⟩⟩

def ofFaceProfile (ha1 : a 1 = 1)
    (p : FacePalette.Profile (faceAlphabet (I := I) r a)) :
    Profile I (r + 1) a := fun X =>
  if h : 2 ≤ X.val.card then
    p ⟨X.val, ⟨h, by have := (mem_completeFaces _ _).mp X.property; omega⟩⟩
  else ⟨0, by
    have hX : X.val.card = 1 := by
      have := (mem_completeFaces _ _).mp X.property
      omega
    rw [hX, ha1]
    exact Nat.zero_lt_one⟩

@[simp] theorem ofFaceProfile_apply_proper (ha1 : a 1 = 1)
    (p : FacePalette.Profile (faceAlphabet (I := I) r a))
    (J : ProperFace (r + 2) I) :
    ofFaceProfile ha1 p
      ⟨J.val, (mem_completeFaces _ _).mpr ⟨by omega, by omega⟩⟩ = p J := by
  simp only [ofFaceProfile, dite_eq_left J.property.1]

@[simp] theorem toFaceProfile_ofFaceProfile (ha1 : a 1 = 1)
    (p : FacePalette.Profile (faceAlphabet (I := I) r a)) :
    toFaceProfile (ofFaceProfile ha1 p) = p := by
  funext J
  exact ofFaceProfile_apply_proper ha1 p J

@[simp] theorem ofFaceProfile_toFaceProfile (ha1 : a 1 = 1)
    (p : Profile I (r + 1) a) : ofFaceProfile ha1 (toFaceProfile p) = p := by
  funext X
  by_cases h : 2 ≤ X.val.card
  · simp only [ofFaceProfile, dite_eq_left h, toFaceProfile]
  · apply Fin.ext
    have hX : X.val.card = 1 := by
      have := (mem_completeFaces _ _).mp X.property
      omega
    have hp := (p X).isLt.trans_eq (show a X.val.card = 1 by rw [hX, ha1])
    simp only [ofFaceProfile, dite_eq_right h, Fin.val_mk]
    omega

def faceProfileEquiv (ha1 : a 1 = 1) :
    Profile I (r + 1) a ≃ FacePalette.Profile (faceAlphabet (I := I) r a) where
  toFun := toFaceProfile
  invFun := ofFaceProfile ha1
  left_inv := ofFaceProfile_toFaceProfile ha1
  right_inv := toFaceProfile_ofFaceProfile ha1

variable {V : I → Type v} [∀ i, Fintype (V i)]

theorem relation_ofFaceProfile_congr (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (p p' : FacePalette.Profile (faceAlphabet (I := I) r a)) (X : Finset I)
    (heq : ∀ J : ProperFace (r + 2) I, J.val ⊆ X → p J = p' J) :
    relation P (ofFaceProfile ha1 p) X = relation P (ofFaceProfile ha1 p') X := by
  have hp (Y : ↥(completeFaces (I := I) (r + 1))) (hYX : Y.val ⊆ X) :
      ofFaceProfile ha1 p Y = ofFaceProfile ha1 p' Y := by
    by_cases h : 2 ≤ Y.val.card
    · simp only [ofFaceProfile, dite_eq_left h]
      exact heq _ hYX
    · simp only [ofFaceProfile, dite_eq_right h]
  ext x
  simp only [mem_relation]
  constructor <;> intro h Y hYX
  · rw [← hp Y hYX]
    exact h Y hYX
  · rw [hp Y hYX]
    exact h Y hYX

def faceProfileCell (P : Labeling V (r + 1) a) (e : Face (r + 2) I)
    (p : FacePalette.LocalProfile (faceAlphabet (I := I) r a) e) :
    Finset (LocalVertices V e.val) :=
  Finset.univ.filter fun x => ∀ J : FacePalette.LocalFace e,
    P.label ⟨J.val.val, (mem_completeFaces _ _).mpr
      ⟨by have := J.val.property; omega, by have := J.val.property; omega⟩⟩
      (restrict J.property x) = p J

@[simp] theorem mem_faceProfileCell (P : Labeling V (r + 1) a)
    (e : Face (r + 2) I)
    (p : FacePalette.LocalProfile (faceAlphabet (I := I) r a) e)
    (x : LocalVertices V e.val) :
    x ∈ faceProfileCell P e p ↔ ∀ J : FacePalette.LocalFace e,
      P.label ⟨J.val.val, (mem_completeFaces _ _).mpr
        ⟨by have := J.val.property; omega, by have := J.val.property; omega⟩⟩
        (restrict J.property x) = p J := by
  simp only [faceProfileCell, Finset.mem_filter, Finset.mem_univ, true_and]

theorem faceProfileCell_restrict (P : Labeling V (r + 1) a) (ha1 : a 1 = 1)
    (p : FacePalette.Profile (faceAlphabet (I := I) r a)) (e : Face (r + 2) I) :
    faceProfileCell P e (FacePalette.restrict _ p e) =
      relation P (ofFaceProfile ha1 p) e.val := by
  ext x
  rw [mem_faceProfileCell, mem_relation]
  constructor
  · intro h Y hYe
    by_cases hY : 2 ≤ Y.val.card
    · simpa only [ofFaceProfile, dite_eq_left hY, FacePalette.restrict] using
        h ⟨⟨Y.val, ⟨hY, by have := (mem_completeFaces _ _).mp Y.property; omega⟩⟩, hYe⟩
    · apply Fin.ext
      have hcard : Y.val.card = 1 := by
        have := (mem_completeFaces _ _).mp Y.property
        omega
      have hlabel := (P.label Y (restrict hYe x)).isLt.trans_eq
        (show a Y.val.card = 1 by rw [hcard, ha1])
      have hp := (ofFaceProfile ha1 p Y).isLt.trans_eq
        (show a Y.val.card = 1 by rw [hcard, ha1])
      omega
  · intro h J
    simpa only [ofFaceProfile_apply_proper, FacePalette.restrict] using
      h ⟨J.val.val, (mem_completeFaces _ _).mpr
        ⟨by have := J.val.property; omega, by have := J.val.property; omega⟩⟩ J.property

end SingletonTransfer.Regularity.ComplexPartition
