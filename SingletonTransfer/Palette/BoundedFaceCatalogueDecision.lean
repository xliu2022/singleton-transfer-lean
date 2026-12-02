module

public import SingletonTransfer.Palette.BoundedFaceCatalogue
public import SingletonTransfer.Palette.HigherFaceMarginalDecision

/-! # Ordinary executable enumeration of the exact bounded palette catalogue -/

@[expose] public section

namespace SingletonTransfer.FaceCatalogue

open Finset

universe u

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

def finiteSupport (p : AuxiliaryCode s n T) : KGraph (s + 1) (Fin n) where
  edges := (univ.filter fun E : Face (s + 1) (Fin n) => (p E).Nonempty).image Subtype.val
  uniform := by
    intro E hE
    obtain ⟨U, _, rfl⟩ := mem_image.mp hE
    exact U.property

omit [Fintype B] [DecidableEq B] in
theorem finiteSupport_eq (G : KGraph (s + 1) B) (p : Code s n T B) :
    finiteSupport p.1 = (decode G p).aux.support := by
  apply KGraph.ext
  rfl

def CheckValid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) (p : Code s n T B) : Prop :=
  (∀ U : Face s (Fin n), d * n ≤ ((finiteSupport p.1).codegree U.val : ℚ)) ∧
  ((decode G p).aux.marginalCertificate T).isSome = true ∧
  (∀ U ∈ R, d * n ≤ ((p.2 U).card : ℚ)) ∧ ∀ U, U ∉ R → p.2 U = ∅

instance (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) (p : Code s n T B) :
    Decidable (CheckValid G R d p) := by
  unfold CheckValid
  infer_instance

omit [Fintype B] [DecidableEq B] in
theorem checkValid_iff (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) (p : Code s n T B) :
    CheckValid G R d p ↔ Valid G R d p := by
  unfold CheckValid Valid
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

def candidates (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ) : Finset (Code s n T B) :=
  univ.filter (CheckValid G R d)

@[simp] theorem mem_candidates (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (p : Code s n T B) : p ∈ candidates G R d ↔ Valid G R d p := by
  simp only [candidates, mem_filter, mem_univ, true_and, checkValid_iff]

theorem candidates_nonempty (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : (d : ℝ) * n ≤ (n : ℝ) - s) :
    (candidates (n := n) (T := T) G R d).Nonempty := by
  refine ⟨completeCode R, (mem_candidates G R d _).mpr ?_⟩
  exact completeCode_valid G R d hd hT hdegree

end SingletonTransfer.FaceCatalogue
