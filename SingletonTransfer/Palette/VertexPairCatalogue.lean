module

public import SingletonTransfer.Palette.RootLabellingFiniteSearch
public import SingletonTransfer.Palette.RationalCoordinateDegree
public import SingletonTransfer.Palette.EncodedCatalogue
public import SingletonTransfer.Theorems.VertexPairProductSelector

/-!
# The finite vertex-pair catalogue

Every entry has positive order, a rainbow relation, uniformly large
average coordinate degrees, and no valid root labelling. All tests use
finite maps and rational arithmetic. Given the integer order cutoff,
the catalogue and its complete product are executable finite data.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open WeightedKernel

universe u v w
variable {ι : Type u} {C : ι → Type v}

def VertexPairCataloguePredicate (A : ∀ i, Palette 3 (C i)) (q : ℕ)
    {n : ℕ} (P : Palette 3 (Fin n)) : Prop :=
  0 < n ∧ P.Rainbow ∧
    (¬ ∃ ρ : Fin n → Option (Fin q), ValidRootLabelling A P ρ) ∧
      UniformAverageDegreeCertificate P q

instance [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (A : ∀ i, Palette 3 (C i)) (q : ℕ) {n : ℕ} (P : Palette 3 (Fin n)) :
    Decidable (VertexPairCataloguePredicate A q P) := by
  unfold VertexPairCataloguePredicate
  infer_instance

def VertexPairCatalogue (A : ∀ i, Palette 3 (C i)) (q b : ℕ) :=
  {P : BoundedPalette 3 b // VertexPairCataloguePredicate A q P.palette}

instance (A : ∀ i, Palette 3 (C i)) (q b : ℕ) :
    DecidableEq (VertexPairCatalogue A q b) := by
  unfold VertexPairCatalogue BoundedPalette
  infer_instance

instance [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (A : ∀ i, Palette 3 (C i)) (q b : ℕ) : Fintype (VertexPairCatalogue A q b) := by
  unfold VertexPairCatalogue
  infer_instance

instance [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (A : ∀ i, Palette 3 (C i)) (q b : ℕ) : Encodable (VertexPairCatalogue A q b) := by
  unfold VertexPairCatalogue BoundedPalette
  infer_instance

namespace VertexPairCatalogue

variable {A : ∀ i, Palette 3 (C i)} {q b : ℕ}

def order (P : VertexPairCatalogue A q b) : ℕ := P.val.order

def palette (P : VertexPairCatalogue A q b) : Palette 3 (Fin P.order) := P.val.palette

theorem order_pos (P : VertexPairCatalogue A q b) : 0 < P.order := P.property.1

theorem order_le (P : VertexPairCatalogue A q b) : P.order ≤ b := P.val.order_le

theorem rainbow (P : VertexPairCatalogue A q b) : P.palette.Rainbow := P.property.2.1

theorem invalid (P : VertexPairCatalogue A q b) :
    ¬ ∃ ρ : Fin P.order → Option (Fin q), ValidRootLabelling A P.palette ρ :=
  P.property.2.2.1

theorem degree (P : VertexPairCatalogue A q b) :
    P.palette.AverageCoordinateDegreeAbove (uniformFinWeight P.order) (shadowSelectorThreshold q) := by
  intro x _
  exact (uniformAverageDegreeCertificate_iff P.palette q).mp P.property.2.2.2 x

def ofFinitePalette (P : FinitePalette 3) (hsize : P.order ≤ b)
    (hP : VertexPairCataloguePredicate A q P.palette) : VertexPairCatalogue A q b :=
  ⟨⟨⟨P.order, Nat.lt_succ_of_le hsize⟩, P.palette⟩, hP⟩

section Finite

variable [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

def product (A : ∀ i, Palette 3 (C i)) (q b : ℕ) :
    Palette 3 (∀ P : VertexPairCatalogue A q b, Fin P.order) := pi palette

def projection (A : ∀ i, Palette 3 (C i)) (q b : ℕ)
    (P : VertexPairCatalogue A q b) : Hom (product A q b) P.palette := evalHom palette P

instance encodableProductColor (A : ∀ i, Palette 3 (C i)) (q b : ℕ) :
    Encodable (∀ P : VertexPairCatalogue A q b, Fin P.order) :=
  Encodable.ofEquiv _ (Equiv.piEquivSubtypeSigma (VertexPairCatalogue A q b)
    (fun P => Fin P.order))

def encodedProduct (A : ∀ i, Palette 3 (C i)) (q b : ℕ) : FinitePalette 3 :=
  ⟨Fintype.card (∀ P : VertexPairCatalogue A q b, Fin P.order),
    (product A q b).image Encodable.fintypeEquivFin⟩

def toEncodedProduct (A : ∀ i, Palette 3 (C i)) (q b : ℕ) :
    Hom (product A q b) (encodedProduct A q b).palette :=
  (product A q b).toImage Encodable.fintypeEquivFin

def fromEncodedProduct (A : ∀ i, Palette 3 (C i)) (q b : ℕ) :
    Hom (encodedProduct A q b).palette (product A q b) := by
  let e : (∀ P : VertexPairCatalogue A q b, Fin P.order) ≃
      Fin (encodedProduct A q b).order := Encodable.fintypeEquivFin
  refine { toFun := e.symm, map_tuple := ?_ }
  intro t ht
  change t ∈ ((product A q b).image e).tuples at ht
  obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
  have he : e.symm ∘ (e ∘ s) = s := by
    funext i
    exact e.symm_apply_apply (s i)
  rw [he]
  exact hs

theorem product_not_hom_to_rootClass [Nonempty ι] {h : ℕ}
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q)
    (hA : ∀ i, (A i).Rainbow) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {V : Type w} [Fintype V] [DecidableEq V] (T : Palette 3 V) (hT : RootClass A q T) :
    ¬ Nonempty (Hom (product A q b) T) := by
  rintro ⟨f⟩
  obtain ⟨P, ρ, hρ⟩ := exists_valid_factor_of_dense_shadow_product_hom hh hq
    (fun P : VertexPairCatalogue A q b => P.rainbow) hA hsize
    (fun P => isProbabilityWeight_uniformFinWeight P.order_pos)
    (fun P _ => div_pos zero_lt_one (Nat.cast_pos.mpr P.order_pos))
    (fun P => P.degree) f hT
  exact P.invalid ⟨ρ, hρ⟩

theorem encodedProduct_not_hom_to_rootClass [Nonempty ι] {h : ℕ}
    (hh : 1 ≤ h) (hq : 2 ^ 100 * h ^ 8 ≤ q)
    (hA : ∀ i, (A i).Rainbow) (hsize : ∀ i, Fintype.card (C i) ≤ h)
    {V : Type w} [Fintype V] [DecidableEq V] (T : Palette 3 V) (hT : RootClass A q T) :
    ¬ Nonempty (Hom (encodedProduct A q b).palette T) := by
  rintro ⟨f⟩
  exact product_not_hom_to_rootClass hh hq hA hsize T hT
    ⟨f.comp (toEncodedProduct A q b)⟩

end Finite
end VertexPairCatalogue
end SingletonTransfer.Palette
