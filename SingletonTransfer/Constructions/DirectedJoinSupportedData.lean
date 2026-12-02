module

public import SingletonTransfer.Constructions.DirectedJoin
public import SingletonTransfer.Palette.ExtendSupportedEmbedding

/-! A supported all-data copy in a large join data part extends over every source isolate. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedJoin

open Palette

universe u v
variable {C : Type u} {V : Type v} [Fintype C] [Fintype V] [Nonempty V]

theorem exists_data_embedding (A : Palette 3 C) (P : Palette 3 V) {q t : ℕ}
    (e : Embedding A (relation P q t))
    (hdata : ∀ c ∈ A.tupleSupport, color (e c) = none)
    (hcard : Fintype.card C ≤ Fintype.card V) : Nonempty (Embedding A P) := by
  classical
  have hl : ∀ c : A.tupleSupport, ∃ v : V, e c.val = Sum.inl v := by
    intro c
    cases he : e c.val with
    | inl v => exact ⟨v,rfl⟩
    | inr p =>
      have hh := hdata c.val c.property
      simp only [he,color] at hh
      cases hh
  choose g hg using hl
  have hinj : Function.Injective g := by
    intro c d hcd
    apply Subtype.ext
    apply e.injective
    rw [hg c,hg d,hcd]
  let f : Embedding (A.induce A.tupleSupport) P := {
    toFun := g
    injective := hinj
    map_tuple := by
      intro s hs
      have he := e.map_tuple (Subtype.val ∘ s) (mem_induce.mp hs)
      have heq : e.toFun ∘ (Subtype.val ∘ s) = Sum.inl ∘ (g ∘ s) :=
        funext fun j => hg (s j)
      rw [heq,mem_data] at he
      exact he }
  exact exists_embedding_of_supported_embedding A P f hcard

end SingletonTransfer.DirectedJoin
