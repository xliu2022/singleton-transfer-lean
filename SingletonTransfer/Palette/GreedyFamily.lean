module

public import SingletonTransfer.Palette.Embeddings
public import SingletonTransfer.Hypergraph.GreedyFamily

/-! Actual mutually disjoint directed copies with independently varying source types. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v w
variable {k f : ℕ} {ι : Type u} {V : Type v} [DecidableEq V]

theorem exists_disjoint_family_embeddings (F : ι → Palette k (Fin f)) (G : Palette k V)
    (I : Type w) [Fintype I] (P : I → (Σ i, Embedding (F i) G) → Prop)
    (extend : ∀ i (S : Finset V), S.card ≤ Fintype.card I*f →
      ∃ c : Σ j, Embedding (F j) G, P i c ∧ ∀ v, c.2 v ∉ S) :
    ∃ c : I → Σ j, Embedding (F j) G, (∀ i, P i (c i)) ∧
      Function.Injective (fun p : I × Fin f => (c p.1).2 p.2) := by
  apply FiniteGreedy.exists_disjoint_choices_indexed
    (fun c : Σ j, Embedding (F j) G => fun v => c.2 v)
    (fun c => c.2.injective) I P
  simpa only [Fintype.card_fin] using extend

end SingletonTransfer.Palette
