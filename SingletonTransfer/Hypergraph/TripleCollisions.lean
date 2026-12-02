module

public import SingletonTransfer.Hypergraph.TripleSlices
public import SingletonTransfer.Hypergraph.OrderedPair
public import SingletonTransfer.Weighted.AlignedSampling

/-! Exact pair orientations and the three linear diagonal losses in a centre slice. -/

@[expose] public section

namespace SingletonTransfer

open WeightedKernel
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
theorem tripleTuple_injective_iff (v a b : V) :
    Function.Injective (tripleTuple v (a,b)) ↔ v ≠ a ∧ v ≠ b ∧ a ≠ b := by
  constructor
  · intro h
    refine ⟨?_,?_,?_⟩
    · intro ha
      exact (by decide : (0 : Fin 3) ≠ 1) (h ha)
    · intro hb
      exact (by decide : (0 : Fin 3) ≠ 2) (h hb)
    · intro hab
      exact (by decide : (1 : Fin 3) ≠ 2) (h hab)
  · rintro ⟨hva,hvb,hab⟩ i j hij
    fin_cases i <;> fin_cases j <;> simp_all [tripleTuple,eq_comm]

omit [Fintype V] in
theorem tripleTuple_edge (v a b : V) : KGraph.tupleEdge (tripleTuple v (a,b)) = {v,a,b} := by
  ext z
  simp only [KGraph.mem_tupleEdge,Finset.mem_insert,Finset.mem_singleton]
  constructor
  · rintro ⟨i,hi⟩
    fin_cases i
    · exact Or.inl hi.symm
    · exact Or.inr (Or.inl hi.symm)
    · exact Or.inr (Or.inr hi.symm)
  · rintro (rfl|rfl|rfl)
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩

theorem triple_slice_collision_sum_le (v : V) (A B : Finset V) :
    (∑ ab ∈ A ×ˢ B, if Function.Injective (tripleTuple v ab) then (0 : ℝ) else 1) ≤
      3*(Fintype.card V : ℝ) := by
  classical
  have hpoint (ab : V × V) :
      (if Function.Injective (tripleTuple v ab) then (0 : ℝ) else 1) ≤
        (if ab.1 = v then 1 else 0)+(if ab.2 = v then 1 else 0)+(if ab.1 = ab.2 then 1 else 0) := by
    rcases ab with ⟨a,b⟩
    simp only [tripleTuple_injective_iff]
    by_cases hav : a = v <;> by_cases hbv : b = v <;> by_cases hab : a = b <;>
      simp_all [eq_comm]
  calc
    _ ≤ ∑ ab ∈ A ×ˢ B, ((if ab.1 = v then (1 : ℝ) else 0)+
        (if ab.2 = v then 1 else 0)+(if ab.1 = ab.2 then 1 else 0)) :=
      Finset.sum_le_sum fun ab _ => hpoint ab
    _ ≤ ∑ ab : V × V, ((if ab.1 = v then (1 : ℝ) else 0)+
        (if ab.2 = v then 1 else 0)+(if ab.1 = ab.2 then 1 else 0)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      intro ab _ _
      positivity
    _ = _ := by
      have h1 : (∑ ab : V × V, if ab.1 = v then (1 : ℝ) else 0) = Fintype.card V := by
        rw [Fintype.sum_prod_type,Finset.sum_comm]
        simp
      have h2 : (∑ ab : V × V, if ab.2 = v then (1 : ℝ) else 0) = Fintype.card V := by
        rw [Fintype.sum_prod_type]
        simp
      have h3 : (∑ ab : V × V, if ab.1 = ab.2 then (1 : ℝ) else 0) = Fintype.card V := by
        rw [Fintype.sum_prod_type]
        simp
      rw [Finset.sum_add_distrib,Finset.sum_add_distrib,h1,h2,h3]
      ring

end SingletonTransfer

namespace SingletonTransfer.Face

universe u
variable {V : Type u} [LinearOrder V]

def pairOrientations (q : Face 2 V) : Finset (V × V) :=
  {(q.lower,q.upper),(q.upper,q.lower)}

theorem card_pairOrientations_le (q : Face 2 V) : (pairOrientations q).card ≤ 2 := by
  exact (Finset.card_insert_le _ _).trans (by simp)

theorem mem_pairOrientations_of_subset (q : Face 2 V) (v a b : V)
    (hv : v ∉ q.val) (hsub : q.val ⊆ {v,a,b}) : (a,b) ∈ pairOrientations q := by
  have hqab : q.val ⊆ {a,b} := by
    intro z hz
    have h := hsub hz
    simp only [Finset.mem_insert,Finset.mem_singleton] at h ⊢
    rcases h with h|h
    · exact (hv (h ▸ hz)).elim
    · exact h
  have heq : q.val = {a,b} := Finset.eq_of_subset_of_card_le hqab (by
    rw [q.property]
    exact (Finset.card_insert_le _ _).trans (by simp))
  have hab : a ≠ b := by
    intro hab
    have hc := q.property
    rw [heq,hab] at hc
    simp at hc
  have ha : a = q.lower ∨ a = q.upper := (q.mem_pair_iff a).mp (by rw [heq]; simp)
  have hb : b = q.lower ∨ b = q.upper := (q.mem_pair_iff b).mp (by rw [heq]; simp)
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl
  · exact (hab rfl).elim
  · exact Finset.mem_insert_self _ _
  · exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  · exact (hab rfl).elim

end SingletonTransfer.Face
