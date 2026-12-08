module

public import SingletonTransfer.Structure.Join
public import SingletonTransfer.Structure.EditPairLink
public import Mathlib.Data.Fintype.CardEmbedding

/-!
# Counting root completions in the finite join

Every injection of completion positions into available root classes, followed
by a choice of one vertex in each selected class, supplies an ordered edge
completion.  The count keeps the full descending-factorial coefficient.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {m : ℕ} {D : Type u} {I : Type v} {R : I → Type w}
  [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)]

def availableRootClasses (x y : JoinVertex D R) : Finset I :=
  Finset.univ.filter (fun i => some i ≠ joinRootLabel x ∧ some i ≠ joinRootLabel y)

omit [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem mem_availableRootClasses (x y : JoinVertex D R) (i : I) :
    i ∈ availableRootClasses x y ↔
      some i ≠ joinRootLabel x ∧ some i ≠ joinRootLabel y := by
  simp [availableRootClasses]

omit [Fintype D] [DecidableEq D] [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem card_availableRootClasses (x y : JoinVertex D R) :
    Fintype.card I - 2 ≤ (availableRootClasses x y).card := by
  let bad (z : JoinVertex D R) := Finset.univ.filter (fun i : I => some i = joinRootLabel z)
  have hbad (z : JoinVertex D R) : (bad z).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro a ha b hb
    exact Option.some.inj ((Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hb).2.symm)
  have heq : availableRootClasses x y = Finset.univ \ (bad x ∪ bad y) := by
    ext i
    simp [availableRootClasses, bad]
  have hcard := Finset.card_union_le (bad x) (bad y)
  have hx := hbad x
  have hy := hbad y
  rw [heq, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
  omega

abbrev RootCompletionChoice (m : ℕ) (A : Finset I) (R : I → Type w) :=
  Σ σ : Fin m ↪ A, (j : Fin m) → R (σ j).val

def rootCompletionTuple {A : Finset I} (c : RootCompletionChoice m A R) :
    Fin m → JoinVertex D R := fun j => Sum.inr ⟨(c.1 j).val, c.2 j⟩

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
@[simp] theorem rootCompletionTuple_label {A : Finset I} (c : RootCompletionChoice m A R)
    (j : Fin m) :
    joinRootLabel (rootCompletionTuple (D := D) c j) = some (c.1 j).val := rfl

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem rootCompletionTuple_injective {A : Finset I} (c : RootCompletionChoice m A R) :
    Function.Injective (rootCompletionTuple (D := D) c) := by
  intro i j hij
  apply c.1.injective
  apply Subtype.ext
  have h := congrArg joinRootLabel hij
  exact Option.some.inj h

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem rootCompletionTuple_choice_injective (A : Finset I) :
    Function.Injective (rootCompletionTuple (D := D) (m := m) (A := A) (R := R)) := by
  rintro ⟨σ, f⟩ ⟨τ, g⟩ h
  have hστ : σ = τ := by
    ext j
    exact Option.some.inj (congrArg joinRootLabel (congrFun h j))
  subst τ
  congr 1
  funext j
  have hj := Sum.inr_injective (congrFun h j)
  exact eq_of_heq (Sigma.mk.inj_iff.mp hj).2

omit [Fintype I] [DecidableEq I] [∀ i, DecidableEq (R i)] in
theorem card_rootCompletionChoice_ge (A : Finset I) (M : ℕ)
    (hM : ∀ i ∈ A, M ≤ Fintype.card (R i)) :
    A.card.descFactorial m * M ^ m ≤ Fintype.card (RootCompletionChoice m A R) := by
  rw [Fintype.card_sigma]
  calc
    _ = ∑ _σ : Fin m ↪ A, M ^ m := by
      simp [Fintype.card_embedding_eq]
    _ ≤ ∑ σ : Fin m ↪ A, Fintype.card ((j : Fin m) → R (σ j).val) := by
      apply Finset.sum_le_sum
      intro σ _
      rw [Fintype.card_pi]
      calc
        M ^ m = ∏ _j : Fin m, M := by simp
        _ ≤ _ := Finset.prod_le_prod (fun j _ => hM (σ j).val (σ j).property)

omit [Fintype D] [DecidableEq D] [Fintype I] [DecidableEq I]
  [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] in
theorem rootAdmissible_pair_completion {V : Type u} [DecidableEq V]
    (label : V → Option I) (x y : V) (t : Fin m → V) (hm : 0 < m)
    (ht : Function.Injective (fun j => label (t j)))
    (hroot : ∀ j, label (t j) ≠ none)
    (hx : ∀ j, label (t j) ≠ label x) (hy : ∀ j, label (t j) ≠ label y)
    (hpair : label x = label y → label x = none) :
    RootAdmissible label (insert x (insert y (tupleEdge t))) := by
  constructor
  · refine ⟨t ⟨0, hm⟩, ?_, hroot _⟩
    simp [mem_tupleEdge]
  · intro a ha b hb hab haroot
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (haroot (hpair hab)).elim
      obtain ⟨j, rfl⟩ := mem_tupleEdge.mp hb
      exact (hx j hab.symm).elim
    rcases Finset.mem_insert.mp ha with rfl | ha
    · rcases Finset.mem_insert.mp hb with rfl | hb
      · exact (haroot (hab.symm ▸ hpair hab.symm)).elim
      rcases Finset.mem_insert.mp hb with rfl | hb
      · rfl
      obtain ⟨j, rfl⟩ := mem_tupleEdge.mp hb
      exact (hy j hab.symm).elim
    obtain ⟨i, rfl⟩ := mem_tupleEdge.mp ha
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hx i hab).elim
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact (hy i hab).elim
    obtain ⟨j, rfl⟩ := mem_tupleEdge.mp hb
    exact congrArg t (ht hab)

theorem rootCompletionTuple_mem_pairLink (B : KGraph (m + 2) D)
    (x y : JoinVertex D R) (hxy : x ≠ y) (hm : 0 < m)
    (hpair : joinRootLabel x = joinRootLabel y → joinRootLabel x = none)
    (c : RootCompletionChoice m (availableRootClasses x y) R) :
    rootCompletionTuple c ∈ (pairLink (canonicalJoin B R) x y).toPalette.tuples := by
  rw [mem_toPalette, mem_pairLink]
  let t := rootCompletionTuple (D := D) c
  have hx (j : Fin m) : joinRootLabel (t j) ≠ joinRootLabel x :=
    ((mem_availableRootClasses x y _).mp (c.1 j).property).1
  have hy (j : Fin m) : joinRootLabel (t j) ≠ joinRootLabel y :=
    ((mem_availableRootClasses x y _).mp (c.1 j).property).2
  have hxnot : x ∉ tupleEdge t := by
    rintro hx'
    obtain ⟨j, hj⟩ := mem_tupleEdge.mp hx'
    exact hx j (congrArg joinRootLabel hj)
  have hynot : y ∉ tupleEdge t := by
    rintro hy'
    obtain ⟨j, hj⟩ := mem_tupleEdge.mp hy'
    exact hy j (congrArg joinRootLabel hj)
  have htcard : (tupleEdge t).card = m := tupleEdge_card _ (rootCompletionTuple_injective c)
  refine ⟨htcard, hxnot, hynot, joinCrossEdges_subset_canonicalJoin B ?_⟩
  apply (mem_joinCrossEdges _).mpr
  constructor
  · rw [Finset.card_insert_of_notMem (by simpa using And.intro hxy hxnot),
      Finset.card_insert_of_notMem hynot, htcard]
  · apply rootAdmissible_pair_completion joinRootLabel x y t hm ?_ ?_ hx hy hpair
    · intro i j hij
      exact c.1.injective (Subtype.ext (Option.some.inj hij))
    · intro j
      exact Option.some_ne_none _

/-- The exact lower count, with all available root classes accounted for. -/
theorem canonicalJoin_pairCodegree_lower (B : KGraph (m + 2) D)
    (x y : JoinVertex D R) (hxy : x ≠ y) (hm : 0 < m)
    (hpair : joinRootLabel x = joinRootLabel y → joinRootLabel x = none)
    (M : ℕ) (hM : ∀ i, M ≤ Fintype.card (R i)) :
    (Fintype.card I - 2).descFactorial m * M ^ m ≤
      m.factorial * pairCodegree (canonicalJoin B R) x y := by
  let A := availableRootClasses x y
  have hc : Fintype.card (RootCompletionChoice m A R) ≤
      (pairLink (canonicalJoin B R) x y).toPalette.tuples.card := by
    let f : RootCompletionChoice m A R →
        (pairLink (canonicalJoin B R) x y).toPalette.tuples :=
      fun c => ⟨rootCompletionTuple c,
        rootCompletionTuple_mem_pairLink B x y hxy hm hpair c⟩
    have hf : Function.Injective f := by
      intro c d hcd
      exact rootCompletionTuple_choice_injective A (congrArg Subtype.val hcd)
    simpa only [Fintype.card_coe] using Fintype.card_le_of_injective f hf
  calc
    _ ≤ A.card.descFactorial m * M ^ m :=
      Nat.mul_le_mul_right _ (Nat.descFactorial_le _ (card_availableRootClasses x y))
    _ ≤ Fintype.card (RootCompletionChoice m A R) :=
      card_rootCompletionChoice_ge A M (fun i _ => hM i)
    _ ≤ (pairLink (canonicalJoin B R) x y).toPalette.tuples.card := hc
    _ = _ := card_pairLink_toPalette _ x y hxy

end SingletonTransfer.KGraph
