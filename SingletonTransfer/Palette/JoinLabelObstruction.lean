module

public import SingletonTransfer.Constructions.DirectedJoinPartition

/-! Failure of a literal join partition gives an actual monochromatic tuple or an all-data input embedding. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w z
variable {k : ℕ} {ι : Type u} {C : ι → Type v} {V : Type w} {A : Type z}

theorem joinLabel_obstruction (F : ∀ i, Palette k (C i)) (P : Palette k V)
    (hout : ¬ Nonempty (JoinPartition F P A)) (c : V → Option A) :
    (∃ a t, t ∈ P.tuples ∧ ∀ j, c (t j) = some a) ∨
      ∃ i, ∃ f : Embedding (F i) P, ∀ v, c (f v) = none := by
  classical
  by_cases hroot : ∀ a t, t ∈ P.tuples → ¬ ∀ j, c (t j) = some a
  · right
    by_contra h
    apply hout
    refine ⟨⟨c,hroot,?_⟩⟩
    intro i f
    by_contra hnone
    apply h
    refine ⟨i,f,?_⟩
    intro v
    by_contra hv
    exact hnone ⟨v,hv⟩
  · left
    push Not at hroot
    exact hroot

end SingletonTransfer.Palette
