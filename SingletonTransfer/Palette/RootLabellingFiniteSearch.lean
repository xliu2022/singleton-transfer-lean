module

public import SingletonTransfer.Palette.RootPatternCatalogue

/-!
# Executable root-labelling tests

The test enumerates root labels and maps from each forbidden palette into
the original colour type. No comparison of real capacities is involved.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k q : ℕ} {ι : Type u} {W : ι → Type v}
  [Fintype ι] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)]
  {V : Type w} [Fintype V] [DecidableEq V]

def rootLabellingTest (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (ρ : V → Option (Fin q)) : Prop :=
  NoRepeatedRootLabels P ρ ∧
    ∀ i, ¬ ∃ f : W i → V, (∀ x, ρ (f x) = none) ∧
      ∀ t ∈ (A i).tuples, f ∘ t ∈ P.tuples

instance (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (ρ : V → Option (Fin q)) : Decidable (rootLabellingTest A P ρ) := by
  unfold rootLabellingTest NoRepeatedRootLabels
  infer_instance

omit [Fintype ι] [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)] [DecidableEq V] in
theorem rootLabellingTest_iff (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (ρ : V → Option (Fin q)) :
    rootLabellingTest A P ρ ↔ ValidRootLabelling A P ρ := by
  constructor
  · rintro ⟨hnr, htest⟩
    refine ⟨hnr, ?_⟩
    intro i ⟨f⟩
    apply htest i
    refine ⟨fun x => (f x).val, ?_, ?_⟩
    · intro x
      exact (mem_rootDataColors ρ (f x).val).mp (f x).property
    · intro t ht
      exact mem_induce.mp (f.map_tuple t ht)
  · rintro ⟨hnr, hdef⟩
    refine ⟨hnr, ?_⟩
    intro i ⟨f, hf, hmap⟩
    apply hdef i
    exact ⟨{ toFun := fun x => ⟨f x, (mem_rootDataColors ρ (f x)).mpr (hf x)⟩
             map_tuple := fun t ht => mem_induce.mpr (hmap t ht) }⟩

instance (A : ∀ i, Palette k (W i)) (P : Palette k V)
    (ρ : V → Option (Fin q)) : Decidable (ValidRootLabelling A P ρ) :=
  decidable_of_iff (rootLabellingTest A P ρ) (rootLabellingTest_iff A P ρ)

end SingletonTransfer.Palette
