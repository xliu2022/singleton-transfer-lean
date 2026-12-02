module

public import SingletonTransfer.Constructions.RootClass
public import Mathlib.Data.Fintype.Perm

/-!
# Finite searches for palettes and root deletions

The decision procedures enumerate finite relations, color maps and deletion
sets. They do not compare Lagrangians or use classical proposition decisions.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k : ℕ} {V : Type u} {W : Type v}

instance [DecidableEq V] : DecidableEq (Palette k V) :=
  fun P Q => decidable_of_iff (P.tuples = Q.tuples) (by
    constructor
    · intro h
      cases P
      cases Q
      cases h
      rfl
    · intro h
      exact congrArg Palette.tuples h)

instance [Fintype V] [DecidableEq V] : Fintype (Palette k V) :=
  Fintype.ofEquiv (Finset (Fin k → V))
    { toFun := Palette.mk
      invFun := Palette.tuples
      left_inv := fun _ => rfl
      right_inv := fun P => by cases P; rfl }

instance [Fintype V] [DecidableEq V] (P : Palette k V) : Decidable P.Rainbow := by
  unfold Rainbow
  infer_instance

instance [Fintype V] [DecidableEq V] (P : Palette k V) : Decidable P.Symmetric := by
  unfold Symmetric
  infer_instance

instance [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (P : Palette k V) (Q : Palette k W) : Decidable (Nonempty (Hom P Q)) :=
  decidable_of_iff (∃ f : V → W, ∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples) (by
    constructor
    · rintro ⟨f, hf⟩
      exact ⟨⟨f, hf⟩⟩
    · rintro ⟨f⟩
      exact ⟨f, f.map_tuple⟩)

instance [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]
    (P : Palette k V) (Q : Palette k W) : Decidable (P.HomFree Q) := by
  unfold HomFree
  infer_instance

instance [Fintype V] [DecidableEq V] (P : Palette k V) (R : Finset V) :
    Decidable (NoRepeatedRoots P R) := by
  unfold NoRepeatedRoots
  infer_instance

variable {ι : Type v} {C : ι → Type w}
  [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  [Fintype V] [DecidableEq V]

/-- Test avoidance after a root deletion using maps to the original color type. -/
def rootDeletionTest (A : ∀ i, Palette k (C i)) (q : ℕ) (P : Palette k V) : Prop :=
  ∃ R : Finset V, R.card ≤ q ∧ NoRepeatedRoots P R ∧
    ∀ i, ¬ ∃ f : C i → V, (∀ x, f x ∉ R) ∧
      ∀ t ∈ (A i).tuples, f ∘ t ∈ P.tuples

instance (A : ∀ i, Palette k (C i)) (q : ℕ) (P : Palette k V) :
    Decidable (rootDeletionTest A q P) := by
  unfold rootDeletionTest
  infer_instance

omit [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)] in
theorem rootDeletionTest_iff (A : ∀ i, Palette k (C i)) (q : ℕ) (P : Palette k V) :
    rootDeletionTest A q P ↔ RootClass A q P := by
  constructor
  · rintro ⟨R, hcard, hR, htest⟩
    refine ⟨R, hcard, hR, ?_⟩
    intro i ⟨f⟩
    apply htest i
    refine ⟨fun x => (f x).val, ?_, ?_⟩
    · intro x
      exact Finset.mem_compl.mp (f x).property
    · intro t ht
      exact mem_induce.mp (f.map_tuple t ht)
  · rintro ⟨R, hcard, hR, hdef⟩
    refine ⟨R, hcard, hR, ?_⟩
    intro i ⟨f, hf, hmap⟩
    apply hdef i
    exact ⟨{ toFun := fun x => ⟨f x, Finset.mem_compl.mpr (hf x)⟩
             map_tuple := fun t ht => mem_induce.mpr (hmap t ht) }⟩

instance (A : ∀ i, Palette k (C i)) (q : ℕ) (P : Palette k V) :
    Decidable (RootClass A q P) :=
  decidable_of_iff (rootDeletionTest A q P) (rootDeletionTest_iff A q P)

end SingletonTransfer.Palette
