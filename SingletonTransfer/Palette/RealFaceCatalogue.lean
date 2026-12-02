module

public import SingletonTransfer.Palette.BoundedFaceCatalogueExtraction
public import SingletonTransfer.Palette.BoundedFaceCatalogueDecision

/-!
# The bounded catalogue at an arbitrary real degree threshold

The threshold is used only in finite cardinality inequalities. All palette
data retain the original finite bounded encoding and all core links outside
the prescribed family remain empty.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FaceCatalogue

open Finset

universe u v

attribute [local instance] Classical.propDecidable

variable {s n T : ℕ} {B : Type u} [Fintype B] [DecidableEq B]

def RealValid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (p : Code s n T B) : Prop :=
  (decode G p).aux.support.HasMinCodegree (d * n) ∧
  (decode G p).aux.UniformCliqueMarginals T ∧
  (∀ U ∈ R, d * n ≤ ((decode G p).links U).card) ∧
  ∀ U, U ∉ R → (decode G p).links U = ∅

abbrev RealMember (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ) :=
  {p : Code s n T B // RealValid G R d p}

instance (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ) :
    Fintype (RealMember (n := n) (T := T) G R d) := inferInstanceAs
  (Fintype {p : Code s n T B // RealValid G R d p})

omit [Fintype B] [DecidableEq B] in
theorem realValid_rat (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℚ)
    (p : Code s n T B) : RealValid G R (d : ℝ) p ↔ Valid G R d p := Iff.rfl

omit [Fintype B] [DecidableEq B] in
theorem RealValid.mono {G : KGraph (s + 1) B} {R : Finset (Face s B)}
    {d d' : ℝ} {p : Code s n T B} (h : RealValid G R d p) (hd : d' ≤ d) :
    RealValid G R d' p :=
  ⟨h.1.mono (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)), h.2.1,
    fun U hU => (mul_le_mul_of_nonneg_right hd (Nat.cast_nonneg n)).trans (h.2.2.1 U hU),
    h.2.2.2⟩

omit [Fintype B] in
theorem completeCode_realValid (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (hd : d ≤ 1) (hT : T ≤ n) (hdegree : d * n ≤ (n : ℝ) - s) :
    RealValid (n := n) (T := T) G R d (completeCode R) := by
  have haux : (decode G (completeCode (n := n) (T := T) R)).aux =
      FacePalette.complete (C := Alphabet s n T) := rfl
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

variable {C : ProperFace (s + 1) (Fin n) → Type v}
  [∀ J, Fintype (C J)] [∀ J, Nonempty (C J)]

omit [Fintype B] [DecidableEq B] in
theorem exists_bounded_real_catalogue_representation
    (G : KGraph (s + 1) B) (R : Finset (Face s B)) (d : ℝ)
    (P : FacePalette (s + 1) (Fin n) C) (links : Face s B → Finset (Fin n))
    (hn : 0 < n) (hT : s + 1 ≤ T)
    (hdegree : P.HasMinAverageCodegree (fun J => Reduced.Sampling.uniformWeight (C J)) d)
    (hcliques : P.UniformCliqueMarginals T)
    (hlinks : ∀ U ∈ R, d * n ≤ ((links U).card : ℝ))
    (houtside : ∀ U, U ∉ R → links U = ∅) :
    ∃ p : RealMember (n := n) (T := T) G R d,
      Nonempty (FacePalette.AlphabetMap (decode G p.val).aux P) ∧
      (decode G p.val).links = links := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let p : Code s n T B := ⟨(P.bounded hT).allowed, links⟩
  have haux : (decode G p).aux = P.bounded hT := rfl
  have hvalid : RealValid G R d p := by
    refine ⟨?_, ?_, hlinks, houtside⟩
    · rw [haux, P.bounded_support hT]
      simpa only [Fintype.card_fin] using
        hdegree.support (fun _ => Reduced.Sampling.isProbabilityWeight_uniformWeight)
    · rw [haux]
      exact hcliques.bounded hT
  exact ⟨⟨p, hvalid⟩, ⟨P.boundedMap hT⟩, rfl⟩

end SingletonTransfer.FaceCatalogue
