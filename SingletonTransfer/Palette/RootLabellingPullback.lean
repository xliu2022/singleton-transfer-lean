module

public import SingletonTransfer.Palette.RootPatternCatalogue

/-!
# Valid root labellings pull back along actual palette maps

Both the no-repeated-root condition and the deficient data condition are
preserved by a genuine homomorphism whose root labels agree. Consequently
an invalid labelled pattern cannot map label-preservingly into a valid one.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

universe u v w z
variable {k q : ℕ} {V : Type u} {U : Type v} {ι : Type w} {W : ι → Type z}

attribute [local instance] Classical.propDecidable

theorem NoRepeatedRootLabels.precomp {P : Palette k V} {T : Palette k U}
    (f : Hom P T) {ρ : U → Option (Fin q)} (hρ : NoRepeatedRootLabels T ρ) :
    NoRepeatedRootLabels P (ρ ∘ f) := by
  intro t ht i j r hi hj
  exact hρ (f ∘ t) (f.map_tuple t ht) i j r hi hj

variable [Fintype V] [Fintype U]

/-- The actual induced data palettes map along the same color map. -/
def rootDataPrecompHom {P : Palette k V} {T : Palette k U}
    (f : Hom P T) (ρ : U → Option (Fin q)) :
    Hom (P.induce (rootDataColors (ρ ∘ f))) (T.induce (rootDataColors ρ)) :=
  f.induce _ _ (fun v hv => (mem_rootDataColors ρ (f v)).mpr
    ((mem_rootDataColors (ρ ∘ f) v).mp hv))

theorem ValidRootLabelling.precomp {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {T : Palette k U} (f : Hom P T)
    {ρ : U → Option (Fin q)} (hρ : ValidRootLabelling A T ρ) :
    ValidRootLabelling A P (ρ ∘ f) :=
  ⟨hρ.1.precomp f, hρ.2.precomp (rootDataPrecompHom f ρ)⟩

theorem ValidRootLabelling.pullback {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {T : Palette k U} (f : Hom P T)
    {ρP : V → Option (Fin q)} {ρT : U → Option (Fin q)}
    (hρ : ValidRootLabelling A T ρT) (hlabels : ∀ v, ρT (f v) = ρP v) :
    ValidRootLabelling A P ρP := by
  have he : ρT ∘ f = ρP := funext hlabels
  simpa only [he] using hρ.precomp f

theorem not_validRootLabelling_of_hom {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {T : Palette k U} (f : Hom P T)
    {ρP : V → Option (Fin q)} {ρT : U → Option (Fin q)}
    (hP : ¬ ValidRootLabelling A P ρP) (hlabels : ∀ v, ρT (f v) = ρP v) :
    ¬ ValidRootLabelling A T ρT :=
  fun hT => hP (hT.pullback f hlabels)

theorem ValidRootLabelling.induce {A : ∀ i, Palette k (W i)}
    {P : Palette k V} {ρ : V → Option (Fin q)}
    (hρ : ValidRootLabelling A P ρ) (S : Finset V) :
    ValidRootLabelling A (P.induce S) (fun v => ρ v.val) :=
  hρ.precomp (P.induceHom S)

omit [Fintype U] in
theorem FullTupleSupport.finiteModel {P : Palette k V} (hP : P.FullTupleSupport) :
    P.finiteModel.palette.FullTupleSupport := by
  intro v
  let e := Fintype.equivFin V
  obtain ⟨t, ht, i, hi⟩ := hP (e.symm v)
  refine ⟨e ∘ t, (P.toImage e).map_tuple t ht, i, ?_⟩
  exact (congrArg e hi).trans (e.apply_symm_apply v)

end SingletonTransfer.Palette
