module

public import SingletonTransfer.Constructions.DirectedJoinPartition
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Option

/-! A finite decision procedure for literal root/data partitions, retaining every source vertex. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k : ℕ} {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  {V : Type w} [Fintype V] [DecidableEq V]
  {A : Type z} [Fintype A] [DecidableEq A]

def JoinPartitionTest (F : ∀ i, Palette k (C i)) (P : Palette k V) (A : Type z)
    [Fintype A] : Prop :=
  ∃ χ : V → Option A,
    (∀ a t, t ∈ P.tuples → ¬ ∀ j, χ (t j) = some a) ∧
    ∀ i (f : C i → V), Function.Injective f →
      (∀ t, t ∈ (F i).tuples → f ∘ t ∈ P.tuples) → ∃ v, χ (f v) ≠ none

instance (F : ∀ i, Palette k (C i)) (P : Palette k V) :
    Decidable (JoinPartitionTest F P A) := by
  haveI (χ : V → Option A) : Decidable (∀ i (f : C i → V), Function.Injective f →
      (∀ t, t ∈ (F i).tuples → f ∘ t ∈ P.tuples) → ∃ v, χ (f v) ≠ none) := by
    infer_instance
  unfold JoinPartitionTest
  infer_instance

omit [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  [Fintype V] [DecidableEq V] [DecidableEq A] in
theorem joinPartitionTest_iff (F : ∀ i, Palette k (C i)) (P : Palette k V) :
    JoinPartitionTest F P A ↔ Nonempty (JoinPartition F P A) := by
  constructor
  · rintro ⟨χ,hi,hf⟩
    exact ⟨⟨χ,hi,fun i f => hf i f f.injective f.map_tuple⟩⟩
  · rintro ⟨H⟩
    exact ⟨H.color,H.independent,fun i f hinj hmap => H.data_free i ⟨f,hinj,hmap⟩⟩

instance decidableNonemptyJoinPartition (F : ∀ i, Palette k (C i)) (P : Palette k V) :
    Decidable (Nonempty (JoinPartition F P A)) :=
  decidable_of_iff (JoinPartitionTest F P A) (joinPartitionTest_iff F P)

end SingletonTransfer.Palette
