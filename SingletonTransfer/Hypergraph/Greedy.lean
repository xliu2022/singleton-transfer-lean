module

public import SingletonTransfer.Hypergraph.Codegree
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Fintype.Prod

/-!
# A finite greedy embedding lemma

The extension hypothesis is finite: after deleting a bounded set, a suitable
copy can still be chosen. The conclusion packages all choices into a single
injective map, so disjointness is available without any implicit greedy step.
-/

@[expose] public section

namespace SingletonTransfer.ThreeGraph

universe u v
variable {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]
  [Fintype V]

/-- Choose finitely many disjoint copies, with a separate condition on each copy. -/
theorem exists_disjoint_embeddings (F : ThreeGraph V) (G : ThreeGraph W)
    (r : ℕ) (P : Fin r → Embedding F G → Prop)
    (extend : ∀ i (S : Finset W), S.card ≤ r * Fintype.card V →
      ∃ f : Embedding F G, P i f ∧ ∀ x, f x ∉ S) :
    ∃ f : Fin r → Embedding F G,
      (∀ i, P i (f i)) ∧ Function.Injective (fun p : Fin r × V => f p.1 p.2) := by
  induction r with
  | zero =>
    refine ⟨Fin.elim0, ?_, ?_⟩
    · intro i
      exact Fin.elim0 i
    · intro p
      exact Fin.elim0 p.1
  | succ r ih =>
    obtain ⟨f, hfP, hfinj⟩ := ih (fun i => P i.castSucc) (by
      intro i S hS
      exact extend i.castSucc S (hS.trans (Nat.mul_le_mul_right _ (Nat.le_succ r))))
    let used : Finset W := Finset.univ.image (fun p : Fin r × V => f p.1 p.2)
    have hused : used.card ≤ (r + 1) * Fintype.card V := by
      calc
        used.card ≤ Fintype.card (Fin r × V) := by
          exact (Finset.card_image_le).trans_eq Finset.card_univ
        _ = r * Fintype.card V := by simp
        _ ≤ (r + 1) * Fintype.card V := Nat.mul_le_mul_right _ (Nat.le_succ r)
    obtain ⟨g, hgP, hgavoid⟩ := extend (Fin.last r) used hused
    let all : Fin (r + 1) → Embedding F G := Fin.lastCases g f
    have hall_last : all (Fin.last r) = g := by simp [all]
    have hall_cast (i : Fin r) : all i.castSucc = f i := by simp [all]
    refine ⟨all, ?_, ?_⟩
    · intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simpa only [hall_last] using hgP
      · simpa only [hall_cast] using hfP j
    · rintro ⟨i,x⟩ ⟨j,y⟩ heq
      revert heq
      refine Fin.lastCases ?_ (fun a => ?_) i
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro heq
          have hxy : x = y := g.injective (by simpa only [hall_last] using heq)
          cases hxy
          rfl
        · intro heq
          exfalso
          apply hgavoid x
          have heq' : g x = f b y := by simpa only [hall_last, hall_cast] using heq
          rw [heq']
          exact Finset.mem_image.mpr ⟨(b,y), Finset.mem_univ _, rfl⟩
      · refine Fin.lastCases ?_ (fun b => ?_) j
        · intro heq
          exfalso
          apply hgavoid y
          have heq' : f a x = g y := by simpa only [hall_last, hall_cast] using heq
          rw [← heq']
          exact Finset.mem_image.mpr ⟨(a,x), Finset.mem_univ _, rfl⟩
        · intro heq
          have hp : (a,x) = (b,y) := hfinj (by simpa only [hall_cast] using heq)
          cases hp
          rfl

/-- The same finite greedy lemma for an arbitrary finite index type. -/
theorem exists_disjoint_embeddings_indexed (F : ThreeGraph V) (G : ThreeGraph W)
    (I : Type*) [Fintype I] (P : I → Embedding F G → Prop)
    (extend : ∀ i (S : Finset W), S.card ≤ Fintype.card I * Fintype.card V →
      ∃ f : Embedding F G, P i f ∧ ∀ x, f x ∉ S) :
    ∃ f : I → Embedding F G,
      (∀ i, P i (f i)) ∧ Function.Injective (fun p : I × V => f p.1 p.2) := by
  classical
  let e := Fintype.equivFin I
  obtain ⟨f, hfP, hfinj⟩ := exists_disjoint_embeddings F G (Fintype.card I)
    (fun i => P (e.symm i)) (fun i S hS => extend (e.symm i) S hS)
  refine ⟨fun i => f (e i), ?_, ?_⟩
  · intro i
    simpa using hfP (e i)
  · exact hfinj.comp (Equiv.prodCongr e (Equiv.refl V)).injective

end SingletonTransfer.ThreeGraph
