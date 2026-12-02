module

public import SingletonTransfer.Hypergraph.PairRootLabels

/-! The literal physical root/data class is the complement of the face-label obstruction. -/

@[expose] public section

namespace SingletonTransfer.KGraph

universe u v w
variable {k q : ℕ} {ι : Type u} {C : ι → Type v} {W : Type w} [DecidableEq W]

def PairRootClass (F : ∀ i, KGraph k (C i)) (H : KGraph k W) (q : ℕ) : Prop :=
  ∃ ρ : Face (k-1) W → Option (Fin q),
    ¬ MonochromaticRoot H ρ ∧ ∀ i, ¬ AllStarCopy (F i) H ρ

theorem pairRootDichotomy_iff_not_pairRootClass
    (F : ∀ i, KGraph k (C i)) (H : KGraph k W) :
    pairRootDichotomy F H q ↔ ¬ PairRootClass F H q := by
  classical
  constructor
  · intro h
    rintro ⟨ρ,hmono,hfree⟩
    rcases h ρ with hm | ⟨i,hi⟩
    · exact hmono hm
    · exact hfree i hi
  · intro h ρ
    by_cases hm : MonochromaticRoot H ρ
    · exact Or.inl hm
    · right
      by_contra hn
      exact h ⟨ρ,hm,fun i hi => hn ⟨i,hi⟩⟩

end SingletonTransfer.KGraph
