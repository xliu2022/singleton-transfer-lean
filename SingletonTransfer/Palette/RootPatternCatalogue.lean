module

public import SingletonTransfer.Palette.RootLabelling
public import SingletonTransfer.Palette.FiniteSearch

/-!
# A finite catalogue of bounded invalid root-labelled patterns

Every bounded rainbow relation and every actual root labelling is retained
when it is invalid and every colour lies in a tuple. This broad catalogue
contains all relevant rainbow quotients without choosing representatives of
quotient isomorphism classes.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

universe u v w
attribute [local instance] Classical.propDecidable

variable {k q : ℕ} {V : Type u}

/-- Every ambient colour actually occurs in an allowed tuple. -/
def FullTupleSupport (P : Palette k V) : Prop :=
  ∀ v, ∃ t ∈ P.tuples, ∃ i, t i = v

variable {ι : Type v} {W : ι → Type w}

/-- The actual two conditions for a root labelling. -/
def ValidRootLabelling [Fintype V] (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (ρ : V → Option (Fin q)) : Prop :=
  NoRepeatedRootLabels P ρ ∧ Deficient A (P.induce (rootDataColors ρ))

/-- Raw finite labelled patterns on at most `H` colours. -/
abbrev RootPatternData (q H : ℕ) :=
  Σ m : Fin (H+1), Palette 3 (Fin m.val) × (Fin m.val → Option (Fin q))

/-- All bounded invalid rainbow full-support patterns, including repetitions
up to relabelling. Each member has an actual tuple. -/
def RootPatternCatalogue (A : ∀ i, Palette 3 (W i)) (q H : ℕ) :=
  {b : RootPatternData q H // b.2.1.Rainbow ∧ b.2.1.FullTupleSupport ∧
    b.2.1.tuples.Nonempty ∧ ¬ ValidRootLabelling A b.2.1 b.2.2}

instance (A : ∀ i, Palette 3 (W i)) (q H : ℕ) : Fintype (RootPatternCatalogue A q H) :=
  inferInstanceAs (Fintype {b : RootPatternData q H // b.2.1.Rainbow ∧ b.2.1.FullTupleSupport ∧
    b.2.1.tuples.Nonempty ∧ ¬ ValidRootLabelling A b.2.1 b.2.2})

namespace RootPatternCatalogue

variable {A : ∀ i, Palette 3 (W i)} {H : ℕ}

def order (B : RootPatternCatalogue A q H) : ℕ := B.val.1.val

def palette (B : RootPatternCatalogue A q H) : Palette 3 (Fin B.order) := B.val.2.1

def labels (B : RootPatternCatalogue A q H) : Fin B.order → Option (Fin q) := B.val.2.2

theorem order_le (B : RootPatternCatalogue A q H) : B.order ≤ H :=
  Nat.lt_succ_iff.mp B.val.1.isLt

theorem rainbow (B : RootPatternCatalogue A q H) : B.palette.Rainbow := B.property.1

theorem fullSupport (B : RootPatternCatalogue A q H) : B.palette.FullTupleSupport := B.property.2.1

theorem tuples_nonempty (B : RootPatternCatalogue A q H) : B.palette.tuples.Nonempty := B.property.2.2.1

theorem invalid (B : RootPatternCatalogue A q H) :
    ¬ ValidRootLabelling A B.palette B.labels := B.property.2.2.2

end RootPatternCatalogue
end SingletonTransfer.Palette
