module

public import SingletonTransfer.Density.VertexPair
public import SingletonTransfer.Density.CofaceLinkSampling
public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.Nat.Factorial.Cast

/-!
# Ordered pair tests and actual unordered base faces

The complementary coordinate assignment of an injective ordered pair
defines its actual two-vertex face. Completing the ordered tuple is
exactly adjoining one vertex to that face. Repeated pair inputs never
complete to an edge, and there are exactly `n` such repeated assignments.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TestSystem

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

theorem tupleEdge_completeTuple (s : Fin k) (y : OtherPositions s → V) (v : V) :
    KGraph.tupleEdge (completeTuple s y v) = insert v (Finset.univ.image y) := by
  ext a
  simp only [KGraph.tupleEdge, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert]
  constructor
  · rintro ⟨i, hi⟩
    by_cases his : i = s
    · subst i
      exact Or.inl (by simpa only [completeTuple_free] using hi.symm)
    · exact Or.inr ⟨⟨i, his⟩, by simpa only [completeTuple, dite_eq_right his] using hi⟩
  · rintro (rfl | ⟨i, hi⟩)
    · exact ⟨s, completeTuple_free s y _⟩
    · exact ⟨i.val, (completeTuple_other s y v i).trans hi⟩

def otherTupleFace (s : Fin 3) (y : OtherPositions s → V) (hy : Function.Injective y) :
    Face 2 V :=
  ⟨Finset.univ.image y, by
    rw [Finset.card_image_of_injective _ hy, Finset.card_univ, card_otherPositions]⟩

end SingletonTransfer.TestSystem

namespace SingletonTransfer.KGraph

open TestSystem

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

theorem splitLink_eq_cofaceLink (G : KGraph 3 V) (s : Fin 3) (A : Finset V)
    (y : OtherPositions s → V) (hy : Function.Injective y) :
    G.splitLink s A y = G.cofaceLink (otherTupleFace s y hy) A := by
  ext v
  simp only [splitLink, cofaceLink, Finset.mem_filter, Finset.mem_sdiff,
    mem_toPalette, tupleEdge_completeTuple]
  constructor
  · rintro ⟨hv, he⟩
    refine ⟨⟨hv, ?_⟩, he⟩
    intro hmem
    change v ∈ Finset.univ.image y at hmem
    have hecard := G.uniform _ he
    rw [Finset.insert_eq_of_mem hmem] at hecard
    have hcard := (otherTupleFace s y hy).property
    change (Finset.univ.image y).card = 2 at hcard
    omega
  · exact fun ⟨⟨hv, _⟩, he⟩ => ⟨hv, he⟩

theorem splitLink_empty_of_not_injective (G : KGraph 3 V) (s : Fin 3) (A : Finset V)
    (y : OtherPositions s → V) (hy : ¬ Function.Injective y) :
    G.splitLink s A y = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro v hv
  have hinj := G.toPalette_rainbow _ (Finset.mem_filter.mp hv).2
  apply hy
  intro i j hij
  apply Subtype.ext
  apply hinj
  simpa only [completeTuple_other] using hij

end SingletonTransfer.KGraph

namespace SingletonTransfer.TestSystem

open scoped BigOperators

theorem card_noninjective_otherPositions (s : Fin 3) (n : ℕ) :
    (Finset.univ.filter (fun y : OtherPositions s → Fin n => ¬ Function.Injective y)).card = n := by
  classical
  have hcard : Fintype.card (OtherPositions s) = 2 := by
    simpa only [Nat.reduceSub] using card_otherPositions s
  have hinj : (Finset.univ.filter
      (Function.Injective : (OtherPositions s → Fin n) → Prop)).card = n.descFactorial 2 := by
    calc
      _ = Fintype.card {f : OtherPositions s → Fin n // Function.Injective f} :=
        (Fintype.card_subtype _).symm
      _ = Fintype.card (OtherPositions s ↪ Fin n) :=
        Fintype.card_congr (Equiv.subtypeInjectiveEquivEmbedding _ _)
      _ = _ := by rw [Fintype.card_embedding_eq, hcard, Fintype.card_fin]
  have hsplit := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (OtherPositions s → Fin n))) (p := Function.Injective)
  rw [hinj, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, hcard] at hsplit
  have hreal := congrArg (fun t : ℕ => (t : ℝ)) hsplit
  simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_descFactorial_two] at hreal
  have heq : ((Finset.univ.filter
      (fun y : OtherPositions s → Fin n => ¬ Function.Injective y)).card : ℝ) = n := by
    nlinarith only [hreal]
  exact_mod_cast heq

end SingletonTransfer.TestSystem
