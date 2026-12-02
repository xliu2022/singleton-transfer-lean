module

public import SingletonTransfer.Palette.FiniteSearch
public import SingletonTransfer.Palette.RationalWeights

/-!
# A finite catalogue with rational density certificates

Every color type in the catalogue is a canonical `Fin n` below an explicit
bound. The defining tests use finite maps and rational arithmetic.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

/-- All palettes up to a prescribed number of colors. -/
abbrev BoundedPalette (k b : ℕ) := Σ n : Fin (b + 1), Palette k (Fin n.val)

namespace BoundedPalette

variable {k b : ℕ}

def order (P : BoundedPalette k b) : ℕ := P.1.val

def palette (P : BoundedPalette k b) : Palette k (Fin P.order) := P.2

theorem order_le (P : BoundedPalette k b) : P.order ≤ b := Nat.le_of_lt_succ P.1.isLt

end BoundedPalette

namespace Palette

universe u v w
variable {k q h m : ℕ} {ι : Type u} {C : ι → Type v}

def obstructionBound (h q : ℕ) : ℕ := h * ∑ j ∈ Finset.range (q + 1), h ^ j

def catalogueBound (h q m : ℕ) : ℕ := obstructionBound h q + m

/-- A candidate has a root obstruction and a fixed-denominator density witness.
The Boolean flag requests symmetric candidates for the ordinary construction. -/
def CataloguePredicate (A : ∀ i, Palette k (C i)) (q m : ℕ) (a : ℚ)
    (ordinary : Bool) {V : Type w} [Fintype V] [DecidableEq V]
    (P : Palette k V) : Prop :=
  P.Rainbow ∧ ¬ RootClass A q P ∧ HasDenominatorWeight P m a ∧
    (ordinary = true → P.Symmetric)

instance [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (A : ∀ i, Palette k (C i)) (q m : ℕ) (a : ℚ) (ordinary : Bool)
    {V : Type w} [Fintype V] [DecidableEq V] (P : Palette k V) :
    Decidable (CataloguePredicate A q m a ordinary P) := by
  unfold CataloguePredicate
  infer_instance

/-- The literal finite catalogue of bounded palettes passing these tests. -/
def BaseCatalogue (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ)
    (ordinary : Bool) :=
  {P : BoundedPalette k (catalogueBound h q m) //
    CataloguePredicate A q m a ordinary P.palette}

instance [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Fintype (BaseCatalogue A q h m a ordinary) := by
  unfold BaseCatalogue
  infer_instance

namespace BaseCatalogue

variable {A : ∀ i, Palette k (C i)} {a : ℚ} {ordinary : Bool}

def order (P : BaseCatalogue A q h m a ordinary) : ℕ := P.val.order

def palette (P : BaseCatalogue A q h m a ordinary) : Palette k (Fin P.order) := P.val.palette

theorem order_le (P : BaseCatalogue A q h m a ordinary) :
    P.order ≤ catalogueBound h q m := P.val.order_le

theorem rainbow (P : BaseCatalogue A q h m a ordinary) : P.palette.Rainbow := P.property.1

theorem not_rootClass (P : BaseCatalogue A q h m a ordinary) :
    ¬ RootClass A q P.palette := P.property.2.1

theorem rational_certificate (P : BaseCatalogue A q h m a ordinary) :
    HasDenominatorWeight P.palette m a := P.property.2.2.1

theorem lagrangian_gt (P : BaseCatalogue A q h m a ordinary) (hm : 0 < m) :
    (a : ℝ) < lagrangian P.palette := P.rational_certificate.lagrangian_gt hm

theorem symmetric (P : BaseCatalogue A q h m a true) : P.palette.Symmetric :=
  P.property.2.2.2 rfl

end BaseCatalogue

/-- Relabel any bounded candidate to its canonical catalogue entry, preserving
the integer density certificate and the injective map back to the candidate. -/
theorem exists_baseCatalogue_model
    (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    {V : Type w} [Fintype V] [DecidableEq V] (P : Palette k V)
    (hcard : Fintype.card V ≤ catalogueBound h q m)
    (hP : P.Rainbow) (hout : ¬ RootClass A q P)
    (hcert : HasDenominatorWeight P m a) (hsym : ordinary = true → P.Symmetric) :
    ∃ B : BaseCatalogue A q h m a ordinary,
      ∃ f : Hom B.palette P, Function.Injective f := by
  classical
  let e := Fintype.equivFin V
  let B : BoundedPalette k (catalogueBound h q m) :=
    ⟨⟨Fintype.card V, Nat.lt_succ_of_le hcard⟩, P.image e⟩
  have hB : CataloguePredicate A q m a ordinary B.palette := by
    refine ⟨hP.image e.injective, ?_, hcert.map (P.toImage e), ?_⟩
    · intro hroot
      exact hout ((rootClass_image_equiv_iff P e).mp hroot)
    · intro ho
      exact (hsym ho).image e
  refine ⟨⟨B, hB⟩, imageEquivBack P e, ?_⟩
  exact e.symm.injective

end Palette
end SingletonTransfer
