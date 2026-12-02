module

public import SingletonTransfer.Palette.GuardedCatalogue
public import SingletonTransfer.Palette.FiniteModel
public import Mathlib.Logic.Encodable.Pi

/-!
# Executable finite models of the guarded product

The catalogue entries, their guard choices and all product colours have
explicit encodings. These give a computable bijection with a finite ordinal,
so the face compiler can consume the actual guarded product as finite data.
No colour, including an isolated colour, is removed by this relabelling.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {V : Type u}

/-- Encode the finite tuple relation that is the complete palette record. -/
instance encodable [Encodable V] : Encodable (Palette k V) :=
  Encodable.ofEquiv (Finset (Fin k → V))
    { toFun := Palette.tuples
      invFun := Palette.mk
      left_inv := fun P => by cases P; rfl
      right_inv := fun _ => rfl }

namespace GuardedCatalogue

variable {ι : Type u} {C : ι → Type v}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

instance encodableBase (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Encodable (BaseCatalogue A q h m a ordinary) := by
  unfold BaseCatalogue BoundedPalette
  infer_instance

instance encodableIndex (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Encodable (Index A q h m a ordinary) := by
  let (B : BaseCatalogue A q h m a ordinary) : Encodable (PairGuard.Options B.palette) := by
    unfold PairGuard.Options PairGuard.UncoveredPair PairGuard.Placement
    infer_instance
  unfold Index
  infer_instance

instance encodableColor (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) : Encodable (Color A q h m a ordinary i) := by
  unfold Color PairGuard.Color PairGuard.UncoveredPair PairGuard.FreePositions
  infer_instance

instance encodableProductColor (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Encodable (∀ i : Index A q h m a ordinary, Color A q h m a ordinary i) :=
  Encodable.ofEquiv _
    (Equiv.piEquivSubtypeSigma (Index A q h m a ordinary)
      (Color A q h m a ordinary))

/-- A canonical finite palette containing exactly the complete product relation. -/
def encodedProduct (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) : FinitePalette k :=
  ⟨Fintype.card (∀ i : Index A q h m a ordinary, Color A q h m a ordinary i),
    (product A q h m a ordinary).image Encodable.fintypeEquivFin⟩

/-- The actual product maps bijectively onto its encoded finite model. -/
def toEncodedProduct (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Hom (product A q h m a ordinary) (encodedProduct A q h m a ordinary).palette :=
  (product A q h m a ordinary).toImage Encodable.fintypeEquivFin

/-- The inverse colour bijection is also an executable palette homomorphism. -/
def fromEncodedProduct (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Hom (encodedProduct A q h m a ordinary).palette (product A q h m a ordinary) := by
  let e : (∀ i : Index A q h m a ordinary, Color A q h m a ordinary i) ≃
      Fin (encodedProduct A q h m a ordinary).order := Encodable.fintypeEquivFin
  refine { toFun := e.symm, map_tuple := ?_ }
  intro t ht
  change t ∈ ((product A q h m a ordinary).image e).tuples at ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  have he : e.symm ∘ (e ∘ s) = s := by
    funext i
    exact e.symm_apply_apply (s i)
  rw [he]
  exact hs

theorem encodedProduct_lagrangian (A : ∀ i, Palette k (C i))
    (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    lagrangian (encodedProduct A q h m a ordinary).palette =
      lagrangian (product A q h m a ordinary) :=
  lagrangian_eq_of_homs (fromEncodedProduct A q h m a ordinary)
    (toEncodedProduct A q h m a ordinary)

end GuardedCatalogue
end SingletonTransfer.Palette
