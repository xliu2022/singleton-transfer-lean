module

public import SingletonTransfer.Palette.FiniteCatalogue
public import SingletonTransfer.Palette.PairGuards
public import SingletonTransfer.Palette.Product

/-!
# The guarded finite catalogue and its product

Each bounded base candidate is paired with every finite choice of guard
positions. A Boolean flag selects the general or symmetric guard relation on
the same color type. All enumerations and the actual product are computable.
-/

@[expose] public section

namespace SingletonTransfer.Palette.GuardedCatalogue

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- The actual finite family contains every guard option for every base candidate. -/
abbrev Index (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool) :=
  Σ B : BaseCatalogue A q h m a ordinary, PairGuard.Options B.palette

instance (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    DecidableEq (Index A q h m a ordinary) := by
  letI : DecidableEq (BaseCatalogue A q h m a ordinary) := by
    unfold BaseCatalogue
    infer_instance
  letI (B : BaseCatalogue A q h m a ordinary) : DecidableEq (PairGuard.Options B.palette) := by
    unfold PairGuard.Options
    infer_instance
  unfold Index
  infer_instance

instance [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Fintype (Index A q h m a ordinary) := by
  unfold Index
  infer_instance

/-- Guard colors retain the complete canonical color type of the base entry. -/
abbrev Color (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) := PairGuard.Color i.1.palette i.2

instance (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) : Fintype (Color A q h m a ordinary i) := by
  unfold Color PairGuard.Color
  infer_instance

instance (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) : DecidableEq (Color A q h m a ordinary i) := by
  unfold Color
  infer_instance

def source (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) : Palette k (Fin i.1.order) := i.1.palette

/-- Both branches use exactly the same finite color type. -/
def extension (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) : Palette k (Color A q h m a ordinary i) :=
  if ordinary then PairGuard.symmetricPalette i.1.palette i.2
  else PairGuard.palette i.1.palette i.2

def inclusion (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) :
    Hom (source A q h m a ordinary i) (extension A q h m a ordinary i) where
  toFun := Sum.inl
  map_tuple := by
    intro t ht
    cases ordinary with
    | false => exact (PairGuard.inclusion i.1.palette i.2).map_tuple t ht
    | true => exact (PairGuard.symmetricInclusion i.1.palette i.2).map_tuple t ht

variable {A : ∀ i, Palette k (C i)} {q h m : ℕ} {a : ℚ} {ordinary : Bool}

@[simp] theorem inclusion_apply (i : Index A q h m a ordinary) (x : Fin i.1.order) :
    inclusion A q h m a ordinary i x = Sum.inl x := rfl

theorem inclusion_injective (i : Index A q h m a ordinary) :
    Function.Injective (inclusion A q h m a ordinary i) := Sum.inl_injective

theorem source_rainbow (i : Index A q h m a ordinary) :
    (source A q h m a ordinary i).Rainbow := i.1.rainbow

theorem source_not_rootClass (i : Index A q h m a ordinary) :
    ¬ RootClass A q (source A q h m a ordinary i) := i.1.not_rootClass

theorem source_density (i : Index A q h m a ordinary) (hm : 0 < m) :
    (a : ℝ) < lagrangian (source A q h m a ordinary i) := i.1.lagrangian_gt hm

theorem source_symmetric (i : Index A q h m a ordinary) (ho : ordinary = true) :
    (source A q h m a ordinary i).Symmetric := i.1.property.2.2.2 ho

theorem extension_rainbow (i : Index A q h m a ordinary) :
    (extension A q h m a ordinary i).Rainbow := by
  cases ordinary with
  | false => exact PairGuard.rainbow i.1.palette i.2 i.1.rainbow
  | true => exact PairGuard.symmetricPalette_rainbow i.1.palette i.2 i.1.rainbow

theorem extension_coversPairs (i : Index A q h m a ordinary) :
    CoversPairs (extension A q h m a ordinary i) (inclusion A q h m a ordinary i) := by
  cases ordinary with
  | false => exact PairGuard.coversPairs i.1.palette i.2
  | true => exact PairGuard.symmetricPalette_coversPairs i.1.palette i.2

theorem extension_symmetric (i : Index A q h m a ordinary) (ho : ordinary = true) :
    (extension A q h m a ordinary i).Symmetric := by
  subst ordinary
  exact PairGuard.symmetricPalette_symmetric i.1.palette i.2

theorem extension_not_rootClass (i : Index A q h m a ordinary) :
    ¬ RootClass A q (extension A q h m a ordinary i) := by
  intro hi
  exact source_not_rootClass i
    (hi.of_injective_hom (inclusion A q h m a ordinary i) (inclusion_injective i))

/-- A base candidate mapping injectively to a pair-covered target supplies an
actual guarded catalogue member mapping to that target. -/
theorem exists_extension_hom {W : Type w} [Fintype W]
    (B : BaseCatalogue A q h m a ordinary) {Q : Palette k W}
    (f : Hom B.palette Q) (hf : Function.Injective f)
    (hpair : PairCoveredOn Q Finset.univ) (hsym : ordinary = true → Q.Symmetric) :
    ∃ i : Index A q h m a ordinary,
      Nonempty (Hom (extension A q h m a ordinary i) Q) := by
  cases ordinary with
  | false =>
    obtain ⟨o, F, _⟩ := PairGuard.exists_extension f hf hpair
    exact ⟨⟨B, o⟩, ⟨F⟩⟩
  | true =>
    obtain ⟨o, F, _⟩ := PairGuard.exists_symmetric_extension f hf hpair (hsym rfl)
    exact ⟨⟨B, o⟩, ⟨F⟩⟩

theorem index_nonempty (B : BaseCatalogue A q h m a ordinary) (hk : 2 ≤ k) :
    Nonempty (Index A q h m a ordinary) := by
  obtain ⟨o⟩ := PairGuard.options_nonempty B.palette hk
  exact ⟨⟨B, o⟩⟩

section Finite

variable [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The literal finite product over all guarded catalogue entries. -/
def product (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool) :
    Palette k (∀ i : Index A q h m a ordinary, Color A q h m a ordinary i) :=
  pi (extension A q h m a ordinary)

def projection (A : ∀ i, Palette k (C i)) (q h m : ℕ) (a : ℚ) (ordinary : Bool)
    (i : Index A q h m a ordinary) :
    Hom (product A q h m a ordinary) (extension A q h m a ordinary i) :=
  evalHom (extension A q h m a ordinary) i

theorem product_symmetric (ho : ordinary = true) : (product A q h m a ordinary).Symmetric :=
  symmetric_pi (extension A q h m a ordinary) (fun i => extension_symmetric i ho)

theorem product_rainbow_of_index (i : Index A q h m a ordinary) :
    (product A q h m a ordinary).Rainbow :=
  rainbow_pi_of_factor (extension A q h m a ordinary) i (extension_rainbow i)

theorem product_rainbow [Nonempty (Index A q h m a ordinary)] :
    (product A q h m a ordinary).Rainbow := by
  obtain ⟨i⟩ := (inferInstance : Nonempty (Index A q h m a ordinary))
  exact product_rainbow_of_index i

/-- Projection to the supplied guard turns its target map into a map from the
whole catalogue product. -/
theorem product_hom_of_base_map {W : Type w} [Fintype W]
    (B : BaseCatalogue A q h m a ordinary) {Q : Palette k W}
    (f : Hom B.palette Q) (hf : Function.Injective f)
    (hpair : PairCoveredOn Q Finset.univ) (hsym : ordinary = true → Q.Symmetric) :
    Nonempty (Hom (product A q h m a ordinary) Q) := by
  obtain ⟨i, ⟨F⟩⟩ := exists_extension_hom B f hf hpair hsym
  exact ⟨F.comp (projection A q h m a ordinary i)⟩

end Finite

end SingletonTransfer.Palette.GuardedCatalogue
