module

public import SingletonTransfer.Constructions.RootClass
public import SingletonTransfer.Constructions.RootCapacity

/-!
# Representing every root-class member inside a full extension

The original roots are injected into the q labeled roots, while every remaining
color stays distinct in the data summand.  Thus the representation is an actual
injective homomorphism and also applies when deleting the roots leaves no color.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Label an arbitrary set of at most q roots injectively by `Fin q`. -/
noncomputable def rootLabel (R : Finset V) (hR : R.card ≤ q) : R ↪ Fin q :=
  Classical.choice (Function.Embedding.nonempty_of_card_le (by simpa using hR))

/-- Separate the original colors into the data complement and the labeled roots. -/
def rootPartitionMap (R : Finset V) (e : R ↪ Fin q) (v : V) : (Rᶜ : Finset V) ⊕ Fin q :=
  if h : v ∈ R then Sum.inr (e ⟨v, h⟩) else Sum.inl ⟨v, Finset.mem_compl.mpr h⟩

theorem rootPartitionMap_injective (R : Finset V) (e : R ↪ Fin q) :
    Function.Injective (rootPartitionMap R e) := by
  intro v w he
  by_cases hv : v ∈ R
  · by_cases hw : w ∈ R
    · simpa [rootPartitionMap, hv, hw] using he
    · simp [rootPartitionMap, hv, hw] at he
  · by_cases hw : w ∈ R
    · simp [rootPartitionMap, hv, hw] at he
    · simpa [rootPartitionMap, hv, hw] using he

theorem rootPartitionMap_eq_inr_iff (R : Finset V) (e : R ↪ Fin q) (v : V) (r : Fin q) :
    rootPartitionMap R e v = Sum.inr r ↔ ∃ h : v ∈ R, e ⟨v, h⟩ = r := by
  by_cases h : v ∈ R <;> simp [rootPartitionMap, h]

/-- Every allowed tuple is preserved by separating roots and data. -/
noncomputable def rootPartitionHom (P : Palette k V) (R : Finset V)
    (hR : R.card ≤ q) (hnr : NoRepeatedRoots P R) :
    Hom P ((P.induce Rᶜ).rootExtension q) where
  toFun := rootPartitionMap R (rootLabel R hR)
  map_tuple := by
    intro t ht
    by_cases hr : ∃ i, t i ∈ R
    · apply mem_rootExtension.mpr
      right
      constructor
      · obtain ⟨i, hi⟩ := hr
        exact ⟨i, rootLabel R hR ⟨t i, hi⟩, by simp [rootPartitionMap, hi]⟩
      · intro i j r hi hj
        obtain ⟨hir, hei⟩ := (rootPartitionMap_eq_inr_iff R _ (t i) r).mp hi
        obtain ⟨hjr, hej⟩ := (rootPartitionMap_eq_inr_iff R _ (t j) r).mp hj
        have he : t i = t j :=
          congrArg Subtype.val ((rootLabel R hR).injective (hei.trans hej.symm))
        exact hnr t ht i j hir he
    · have hn (i : Fin k) : t i ∉ R := fun hi => hr ⟨i, hi⟩
      let s : Fin k → (Rᶜ : Finset V) := fun i => ⟨t i, Finset.mem_compl.mpr (hn i)⟩
      apply mem_rootExtension.mpr
      left
      refine ⟨s, ?_, ?_⟩
      · exact mem_induce.mpr ht
      · funext i
        simp [s, rootPartitionMap, hn i]

theorem rootPartitionHom_injective (P : Palette k V) (R : Finset V)
    (hR : R.card ≤ q) (hnr : NoRepeatedRoots P R) :
    Function.Injective (rootPartitionHom P R hR hnr) :=
  rootPartitionMap_injective R (rootLabel R hR)

variable {ι : Type v} {W : ι → Type w}

/-- A root-class witness gives a deficient data palette and an explicit
injective homomorphism into its q-root extension. -/
theorem RootClass.exists_rootExtension_hom {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : RootClass A q P) :
    ∃ R : Finset V, R.card ≤ q ∧ Deficient A (P.induce Rᶜ) ∧
      ∃ f : Hom P ((P.induce Rᶜ).rootExtension q), Function.Injective f := by
  obtain ⟨R, hR, hnr, hD⟩ := hP
  exact ⟨R, hR, hD, rootPartitionHom P R hR hnr, rootPartitionHom_injective P R hR hnr⟩

/-- The explicit injective representation characterizes the literal root class. -/
theorem rootClass_iff_exists_rootExtension_hom {A : ∀ i, Palette k (W i)}
    {P : Palette k V} : RootClass A q P ↔
    ∃ R : Finset V, R.card ≤ q ∧ Deficient A (P.induce Rᶜ) ∧
      ∃ f : Hom P ((P.induce Rᶜ).rootExtension q), Function.Injective f := by
  constructor
  · exact RootClass.exists_rootExtension_hom
  · rintro ⟨R, _, hD, f, hf⟩
    exact (hD.rootExtension q).of_injective_hom f hf

/-- The structural representation gives the capacity upper bound from any
uniform Lagrangian bound on deficient induced data palettes. -/
theorem RootClass.lagrangian_le_phi {A : ∀ i, Palette k (W i)} {P : Palette k V}
    (hP : RootClass A q P) (hq : 0 < q) (hk : 0 < k) {a : ℝ}
    (hdata : ∀ R : Finset V, Deficient A (P.induce Rᶜ) → lagrangian (P.induce Rᶜ) ≤ a) :
    lagrangian P ≤ phi q k a := by
  obtain ⟨R, hR, hD, f, hf⟩ := hP.exists_rootExtension_hom
  exact f.lagrangian_le.trans (lagrangian_rootExtension_le_phi _ q hq hk (hdata R hD))

end SingletonTransfer.Palette
