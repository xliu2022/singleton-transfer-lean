module

public import SingletonTransfer.Palette.RealFaceCatalogue

/-!
# The exact finite catalogue with every bounded nonempty alphabet size

The size of each typed face alphabet is part of the code. Every integer
from one to the manuscript binomial bound occurs, so the list is literal
up to alphabet bijections and does not rely on padding unused symbols.
-/

@[expose] public section

namespace SingletonTransfer.VariableFaceCatalogue

open Finset

universe u v

abbrev SizeChoices (s n T : ℕ) :=
  ∀ J : ProperFace (s + 1) (Fin n), Fin (FacePalette.alphabetBound (s + 1) T n J.val.card + 1)

abbrev Sizes (s n T : ℕ) :=
  {a : SizeChoices s n T // ∀ J, 0 < (a J).val}

abbrev Alphabet {s n T : ℕ} (a : Sizes s n T) (J : ProperFace (s + 1) (Fin n)) :=
  Fin (a.val J).val

instance {s n T : ℕ} (a : Sizes s n T) (J : ProperFace (s + 1) (Fin n)) :
    Nonempty (Alphabet a J) := ⟨⟨0, a.property J⟩⟩

abbrev AuxiliaryCode {s n T : ℕ} (a : Sizes s n T) :=
  ∀ E : Face (s + 1) (Fin n), Finset (FacePalette.LocalProfile (Alphabet a) E)

abbrev Code (s n T : ℕ) (B : Type u) :=
  Σ a : Sizes s n T, AuxiliaryCode a × (Face s B → Finset (Fin n))

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

def decode (G : KGraph (s + 1) B) (p : Code s n T B) :
    CoreFacePalette s B (Fin n) (Alphabet p.1) where
  aux := ⟨p.2.1⟩
  core := G
  links := p.2.2

def finiteSupport (p : Code s n T B) : KGraph (s + 1) (Fin n) where
  edges := (univ.filter fun E : Face (s + 1) (Fin n) => (p.2.1 E).Nonempty).image Subtype.val
  uniform := by
    intro E hE
    obtain ⟨U, _, rfl⟩ := mem_image.mp hE
    exact U.property

omit [Fintype B] [DecidableEq B] in
theorem finiteSupport_eq (G : KGraph (s + 1) B) (p : Code s n T B) :
    finiteSupport p = (decode G p).aux.support := by
  apply KGraph.ext
  rfl

def RealValid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (p : Code s n T B) : Prop :=
  (decode G p).aux.support.HasMinCodegree (d * n) ∧
  (decode G p).aux.UniformCliqueMarginals T ∧
  (∀ U ∈ R, d * n ≤ ((decode G p).links U).card) ∧
  ∀ U, U ∉ R → (decode G p).links U = ∅

abbrev RealMember (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ) :=
  {p : Code s n T B // RealValid G R d p}

noncomputable instance (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ) :
    Fintype (RealMember (n := n) (T := T) G R d) := Fintype.ofFinite _

def CheckValid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (p : Code s n T B) : Prop :=
  (∀ U : Face s (Fin n), d * n ≤ ((finiteSupport p).codegree U.val : ℚ)) ∧
  ((decode G p).aux.marginalCertificate T).isSome = true ∧
  (∀ U ∈ R, d * n ≤ ((p.2.2 U).card : ℚ)) ∧ ∀ U, U ∉ R → p.2.2 U = ∅

instance (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (p : Code s n T B) : Decidable (CheckValid G R d p) := by
  unfold CheckValid
  infer_instance

omit [Fintype B] [DecidableEq B] in
theorem checkValid_iff (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (p : Code s n T B) : CheckValid G R d p ↔ RealValid G R (d : ℝ) p := by
  unfold CheckValid RealValid
  rw [FacePalette.marginalCertificate_isSome_iff, finiteSupport_eq G p]
  constructor
  · rintro ⟨hdegree, hmarg, hlinks, hempty⟩
    refine ⟨?_, hmarg, ?_, hempty⟩
    · intro U hU
      have hc : U.card = s := by omega
      have h := hdegree ⟨U, hc⟩
      exact_mod_cast h
    · intro U hU
      have h := hlinks U hU
      exact_mod_cast h
  · rintro ⟨hdegree, hmarg, hlinks, hempty⟩
    refine ⟨?_, hmarg, ?_, hempty⟩
    · intro U
      have h := hdegree U.val (by rw [U.property])
      exact_mod_cast h
    · intro U hU
      have h := hlinks U hU
      exact_mod_cast h

/-- Exhaustive executable enumeration with the individual alphabet sizes
included as finite data. -/
def candidates (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) :
    Finset (Code s n T B) := univ.filter (CheckValid G R d)

@[simp] theorem mem_candidates (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (p : Code s n T B) : p ∈ candidates G R d ↔ RealValid G R (d : ℝ) p := by
  simp only [candidates, mem_filter, mem_univ, true_and, checkValid_iff]

def oneSizes (s n T : ℕ) : Sizes s n T :=
  ⟨fun J => ⟨1, Nat.lt_succ_iff.mpr (le_max_left _ _)⟩, fun _ => by change 0 < 1; omega⟩

def completeCode (R : Finset (Face s B)) : Code s n T B :=
  ⟨oneSizes s n T, (fun _ => univ), fun U => if U ∈ R then univ else ∅⟩

omit [Fintype B] in
theorem completeCode_realValid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : d * n ≤ (n : ℝ) - s) :
    RealValid (n := n) (T := T) G R d (completeCode R) := by
  have haux : (decode G (completeCode (n := n) (T := T) R)).aux =
      FacePalette.complete (C := Alphabet (oneSizes s n T)) := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [haux]
    apply FacePalette.complete_support_minCodegree.mono
    simpa only [Fintype.card_fin, Nat.add_sub_cancel] using hdegree
  · rw [haux]
    exact FacePalette.complete_uniformCliqueMarginals (by simpa only [Fintype.card_fin] using hT)
  · intro U hU
    change d * n ≤ ((if U ∈ R then univ else ∅ : Finset (Fin n)).card : ℝ)
    rw [ite_eq_left hU, card_univ, Fintype.card_fin]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)
  · intro U hU
    exact ite_eq_right hU

theorem candidates_nonempty (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    (candidates (n := n) (T := T) G R d).Nonempty := by
  refine ⟨completeCode R, (mem_candidates G R d _).mpr ?_⟩
  apply completeCode_realValid G R d _ hT hdegree
  exact_mod_cast hd

omit [Fintype B] in
theorem realMember_nonempty (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : d * n ≤ (n : ℝ) - s) :
    Nonempty (RealMember (n := n) (T := T) G R d) :=
  ⟨⟨completeCode R, completeCode_realValid G R d hd hT hdegree⟩⟩

omit [Fintype B] [DecidableEq B] in
theorem alphabet_bounds (p : Code s n T B) (J : ProperFace (s + 1) (Fin n)) :
    1 ≤ Fintype.card (Alphabet p.1 J) ∧
      Fintype.card (Alphabet p.1 J) ≤ FacePalette.alphabetBound (s + 1) T n J.val.card := by
  simp only [Fintype.card_fin]
  exact ⟨p.1.property J, Nat.lt_succ_iff.mp (p.1.val J).isLt⟩

end SingletonTransfer.VariableFaceCatalogue
