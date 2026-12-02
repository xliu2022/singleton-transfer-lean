module

public import SingletonTransfer.Palette.BoundedHigherFacePalette
public import SingletonTransfer.Palette.CompleteHigherFacePalette
public import SingletonTransfer.Palette.CoreFacePalette

/-! # The actual finite list of bounded face palettes over prescribed cores -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FaceCatalogue

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

abbrev Alphabet (s n T : ℕ) := FacePalette.BoundedAlphabet (s + 1) T (Fin n)

abbrev AuxiliaryCode (s n T : ℕ) :=
  ∀ E : Face (s + 1) (Fin n), Finset (FacePalette.LocalProfile (Alphabet s n T) E)

abbrev Code (s n T : ℕ) (B : Type u) := AuxiliaryCode s n T × (Face s B → Finset (Fin n))

def decode (G : KGraph (s + 1) B) (p : Code s n T B) :
    CoreFacePalette s B (Fin n) (Alphabet s n T) where
  aux := ⟨p.1⟩
  core := G
  links := p.2

def Valid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) (p : Code s n T B) : Prop :=
  (decode G p).aux.support.HasMinCodegree ((d : ℝ) * n) ∧
  (decode G p).aux.UniformCliqueMarginals T ∧
  (∀ U ∈ R, (d : ℝ) * n ≤ ((decode G p).links U).card) ∧
  ∀ U, U ∉ R → (decode G p).links U = ∅

abbrev Member (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) :=
  {p : Code s n T B // Valid G R d p}

instance (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) :
    Fintype (Member (n := n) (T := T) G R d) := Fintype.ofFinite _

def completeCode (R : Finset (Face s B)) : Code s n T B :=
  ⟨fun _ => univ, fun U => if U ∈ R then univ else ∅⟩

omit [Fintype B] in
theorem completeCode_valid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    Valid (n := n) (T := T) G R d (completeCode R) := by
  have haux : (decode G (completeCode (n := n) (T := T) R)).aux =
      FacePalette.complete (C := Alphabet s n T) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [haux]
    apply FacePalette.complete_support_minCodegree.mono
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hdegree
  · rw [haux]
    exact FacePalette.complete_uniformCliqueMarginals (by simpa only [Fintype.card_fin] using hT)
  · intro U hU
    change (d : ℝ) * n ≤ ((if U ∈ R then univ else ∅ : Finset (Fin n)).card : ℝ)
    rw [ite_eq_left hU, card_univ, Fintype.card_fin]
    have hd' : (d : ℝ) ≤ 1 := by exact_mod_cast hd
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd' (Nat.cast_nonneg n)
  · intro U hU
    exact ite_eq_right hU

omit [Fintype B] in
theorem member_nonempty (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    Nonempty (Member (n := n) (T := T) G R d) :=
  ⟨⟨completeCode R, completeCode_valid G R d hd hT hdegree⟩⟩

variable {ι : Type v} [Fintype ι] {V : ι → Type u}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]

abbrev Family (G : ∀ i, KGraph (s + 1) (V i)) (R : ∀ i, Finset (Face s (V i))) (d : ℚ) :=
  Σ i, Member (n := n) (T := T) (G i) (R i) d

instance (G : ∀ i, KGraph (s + 1) (V i)) (R : ∀ i, Finset (Face s (V i))) (d : ℚ) :
    Fintype (Family (n := n) (T := T) G R d) := inferInstanceAs (Fintype (Σ i, Member (G i) (R i) d))

omit [Fintype ι] [∀ i, Fintype (V i)] in
theorem family_nonempty [Nonempty ι]
    (G : ∀ i, KGraph (s + 1) (V i)) (R : ∀ i, Finset (Face s (V i))) (d : ℚ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    Nonempty (Family (n := n) (T := T) G R d) := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  obtain ⟨p⟩ := member_nonempty (G i) (R i) d hd hT hdegree
  exact ⟨⟨i, p⟩⟩

end SingletonTransfer.FaceCatalogue
