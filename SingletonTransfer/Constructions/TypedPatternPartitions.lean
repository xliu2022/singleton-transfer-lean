module

public import SingletonTransfer.Constructions.TypedPatternGraph
public import SingletonTransfer.Constructions.FamilyJoinPartition

/-!
# Pulling an actual join partition back to every typed pattern

The common type coloring comes from one finite graph. The returned
partitions use that same coloring on every occurrence of every type.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

universe u v w z

variable {Q : Type u} {P : Type v} [Fintype Q] [DecidableEq Q]
  [Fintype P] {H k : ℕ}

theorem exists_label_matching_embeddings {L : Type w} [Fintype L] [Nonempty L]
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (G : ∀ p, KGraph k (Fin (b p)))
    (σ : Vertex Q P H (Fintype.card L) → L) :
    ∃ τ : Q → L, ∀ p : P,
      ∃ φ : KGraph.Embedding (G p)
          (graph Fintype.card_pos b type hb G),
        ∀ i : Fin (b p), (φ i).1 = type p i ∧ σ (φ i) = τ (type p i) := by
  let e := Fintype.equivFin L
  obtain ⟨τ, hτ⟩ := exists_color_matching_embeddings Fintype.card_pos
    b type hb G (fun v => e (σ v))
  refine ⟨fun a => e.symm (τ a), ?_⟩
  intro p
  obtain ⟨φ, hφ⟩ := hτ p
  refine ⟨φ, fun i => ⟨(hφ i).1, ?_⟩⟩
  exact e.injective (by simpa only [e.apply_symm_apply] using (hφ i).2)

/-- Admissibility here records the exact finite-family join condition on
every prescribed typed graph, using a single coloring of the type set. -/
def Admissible {ι : Type w} {C : ι → Type z} {L : Type*}
    (F : ∀ i, KGraph k (C i))
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q)
    (G : ∀ p, KGraph k (Fin (b p))) (τ : Q → Option L) : Prop :=
  ∀ p, ∃ J : KGraph.JoinPartition F (G p) L, J.color = τ ∘ type p

theorem admissible_of_joinPartition {ι : Type w} {C : ι → Type z}
    {L : Type*} [Fintype L]
    (F : ∀ i, KGraph k (C i))
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (G : ∀ p, KGraph k (Fin (b p)))
    (J : KGraph.JoinPartition F
      (graph (q := Fintype.card (Option L)) Fintype.card_pos b type hb G) L) :
    ∃ τ : Q → Option L, Admissible F b type G τ := by
  obtain ⟨τ, hτ⟩ := exists_label_matching_embeddings b type hb G J.color
  refine ⟨τ, ?_⟩
  intro p
  obtain ⟨φ, hφ⟩ := hτ p
  refine ⟨J.comap φ, ?_⟩
  funext i
  exact (hφ i).2

end SingletonTransfer.TypedPattern
