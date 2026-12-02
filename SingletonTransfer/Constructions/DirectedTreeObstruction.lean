module

public import SingletonTransfer.Constructions.DirectedTree

/-! Every directed tree raises the actual join-partition obstruction by one class. -/

@[expose] public section

namespace SingletonTransfer.DirectedTree

open Palette

universe u v w z
variable {f : ℕ} {ι : Type u} {κ : Type v} {C : κ → Type w}
  (F : ι → Palette 3 (Fin f)) (σ : Component f → ι) (Base : ∀ i, Palette 3 (C i))

theorem no_joinPartition_of_previous {A : Type z} [Nonempty A]
    (hout : ∀ i (a : A), ¬ Nonempty (JoinPartition Base (F i) {b : A // b ≠ a})) :
    ¬ Nonempty (JoinPartition Base (relation F σ) A) := by
  classical
  rintro ⟨P⟩
  let a : A := Classical.choice inferInstance
  have hroot (b : Fin 2) : ∃ v : Fin f, P.color (rootMap b v) = some a := by
    by_contra h
    have hav : ∀ v : Fin f, P.color (rootMap b v) ≠ some a := by simpa using h
    exact hout (σ (Sum.inl b)) a ⟨(P.comap (rootEmbedding F σ b)).eraseColor a hav⟩
  obtain ⟨u,hu⟩ := hroot 0
  obtain ⟨v,hv⟩ := hroot 1
  have hchild (w : Fin f) : P.color (childMap (u,v) w) ≠ some a := by
    intro hw
    apply P.independent a (spoke (u,v) w) (spoke_mem F σ (u,v) w)
    intro j
    fin_cases j
    · exact hu
    · exact hv
    · exact hw
  exact hout (σ (Sum.inr (u,v))) a
    ⟨(P.comap (childEmbedding F σ (u,v))).eraseColor a hchild⟩

theorem no_joinPartition_succ {q : ℕ}
    (hout : ∀ i, ¬ Nonempty (JoinPartition Base (F i) (Fin q))) :
    ¬ Nonempty (JoinPartition Base (relation F σ) (Fin (q+1))) := by
  apply no_joinPartition_of_previous F σ Base
  intro i a hP
  have hcard : Fintype.card {b : Fin (q+1) // b ≠ a} = q := by
    rw [Fintype.card_subtype_compl]
    simp
  obtain ⟨P⟩ := hP
  exact hout i ⟨P.relabelColors (Fintype.equivFinOfCardEq hcard)⟩

theorem no_joinPartition_one : ¬ Nonempty (JoinPartition F (relation F σ) (Fin 1)) := by
  apply no_joinPartition_succ F σ F
  intro i hP
  obtain ⟨P⟩ := hP
  exact P.impossible_with_empty_colors (Embedding.refl (F i))

end SingletonTransfer.DirectedTree
