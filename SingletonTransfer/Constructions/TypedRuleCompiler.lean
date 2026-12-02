module

public import SingletonTransfer.Constructions.TypedFaceGluing
public import SingletonTransfer.Constructions.TypedPatternPartitions
public import SingletonTransfer.Palette.TypedFaceRules

/-!
# A finite compiler for arbitrary complete higher-face rules

The actual graph consists entirely of rule-admitted edges, while containing
the linear forcing graph. Consequently each of its join partitions induces
one common admissible coloring of all prescribed typed patterns.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TypedPattern

open Finset

universe u v w z

variable {Q : Type u} {P : Type v} [Fintype Q] [DecidableEq Q]
  [Fintype P] {H q k : ℕ}

theorem exists_rule_compiler (hq : 0 < q)
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (G : ∀ p, KGraph k (Fin (b p)))
    (D : Finset Q → Type w) [∀ J, Nonempty (D J)]
    (R : TypedFaceRule.Rule k D)
    (cells : ∀ p, TypedFaceRule.Labels D (type p))
    (hG : ∀ p E, E ∈ (G p).edges → TypedFaceRule.Admits D R (type p) (cells p) E) :
    ∃ labels : TypedFaceRule.Labels D (Prod.fst : Vertex Q P H q → Q),
      Nonempty (KGraph.Embedding (graph hq b type hb G)
        (TypedFaceRule.graph D R Prod.fst labels)) := by
  classical
  obtain ⟨labels, hlabels⟩ := exists_consistent_face_labels hq b type hb D (fun p F _ => cells p F)
  refine ⟨labels, ⟨{
    toFun := id
    injective := Function.injective_id
    map_edge := ?_ }⟩⟩
  intro E hE
  rw [image_id]
  obtain ⟨e, _, he⟩ := mem_biUnion.mp hE
  obtain ⟨source, hsource, himage⟩ := mem_image.mp he
  rw [← himage]
  apply (TypedFaceRule.mem_graph D R Prod.fst labels _).mpr
  apply TypedFaceRule.Admits.map D R Prod.fst (type e.1) labels (cells e.1)
    (occurrenceEmbedding b type e.1 e.2.1 e.2.2.val) rfl
  · intro F hF
    exact hlabels e F hF
  · exact hG e.1 source hsource

/-- The finite realization and all of its face labels are chosen before
the partition of that realization. The output coloring works for every
prescribed pattern at once. -/
theorem exists_admissible_rule_compiler
    {ι : Type w} {C : ι → Type z} {L : Type*} [Fintype L]
    (F : ∀ i, KGraph k (C i))
    (b : P → ℕ) (type : ∀ p, Fin (b p) → Q) (hb : ∀ p, b p ≤ H)
    (G : ∀ p, KGraph k (Fin (b p)))
    (D : Finset Q → Type*) [∀ J, Nonempty (D J)]
    (R : TypedFaceRule.Rule k D)
    (cells : ∀ p, TypedFaceRule.Labels D (type p))
    (hG : ∀ p E, E ∈ (G p).edges → TypedFaceRule.Admits D R (type p) (cells p) E) :
    ∃ labels : TypedFaceRule.Labels D
        (Prod.fst : Vertex Q P H (Fintype.card (Option L)) → Q),
      ∀ _J : KGraph.JoinPartition F (TypedFaceRule.graph D R Prod.fst labels) L,
        ∃ τ : Q → Option L, Admissible F b type G τ := by
  obtain ⟨labels, ⟨emb⟩⟩ := exists_rule_compiler
    (q := Fintype.card (Option L)) Fintype.card_pos b type hb G D R cells hG
  refine ⟨labels, ?_⟩
  intro J
  exact admissible_of_joinPartition F b type hb G (J.comap emb)

end SingletonTransfer.TypedPattern
