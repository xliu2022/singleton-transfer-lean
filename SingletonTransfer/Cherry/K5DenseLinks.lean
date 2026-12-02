module

public import SingletonTransfer.Cherry.K5FiniteAveraging
public import SingletonTransfer.Cherry.K5FiveIndices

/-! Many uniformly dense links contain an actual five-index witness. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open WeightedKernel K5Averaging
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [DecidableEq I] [Fintype X]

theorem exists_five_of_dense_links (A : PairSystem I X) (μ : X → ℝ)
    (hμ : Palette.IsProbabilityWeight μ) (K L : Finset I) (Q : I → I → X)
    {d error : ℝ} (hd : 0 ≤ d) (hdone : d ≤ 1)
    (hKL : Disjoint K L) (hsizeL : 1 ≤ error * (L.card : ℝ))
    (hsizeK : 3 ≤ d ^ (L.card ^ 2) * (K.card : ℝ))
    (hdense : A.CompletionDense μ d)
    (hlink : ∀ l ∈ L, ∀ i ∈ K, ∀ j ∈ K, ∀ k ∈ K,
      i ≠ j → i ≠ k → j ≠ k → error <
        A.tripleMass μ i j k (A.link Q l i j) (A.link Q l i k) (A.link Q l j k)) :
    Nonempty A.FiveWitness := by
  let T := L × L
  let P : T → I → X → Prop := fun t k v => t.1.val ≠ t.2.val →
    A.Edge k t.1.val t.2.val (Q k t.1.val) (Q k t.2.val) v
  have hkl (k : I) (hk : k ∈ K) (l : I) (hl : l ∈ L) : k ≠ l := by
    intro h
    subst l
    exact Finset.disjoint_left.mp hKL hk hl
  have hP (t : T) (k : I) (hk : k ∈ K) : d ≤ event μ (P t k) := by
    by_cases ht : t.1.val = t.2.val
    · have hevent := event_congr μ (P := P t k) (Q := fun _ => True)
        (fun v => by simp only [P,ht,ne_eq,not_true_eq_false,false_implies])
      rw [hevent]
      simpa only [event,ite_true,mean_const hμ] using hdone
    · have hc := hdense k t.1.val t.2.val
        (hkl k hk _ t.1.property) (hkl k hk _ t.2.property) ht
        (Q k t.1.val) (Q k t.2.val)
      exact hc.trans_eq (event_congr μ (fun v => by
        simp only [P,ne_eq,ht,not_false_eq_true,true_implies])).symm
  obtain ⟨x,hx⟩ := exists_common_columns μ hμ K P hd hP
  let K' := K.filter (fun k => ∀ t, P t k (x t))
  have hK' : 3 ≤ (K'.card : ℝ) := by
    apply hsizeK.trans
    simpa only [T,Fintype.card_prod,Fintype.card_coe,sq] using hx
  obtain ⟨i,hi,j,hj,k,hk,hij,hik,hjk⟩ := Finset.two_lt_card.mp
    (show 2 < K'.card by exact_mod_cast hK')
  have hiK : i ∈ K := (Finset.mem_filter.mp hi).1
  have hjK : j ∈ K := (Finset.mem_filter.mp hj).1
  have hkK : k ∈ K := (Finset.mem_filter.mp hk).1
  let E : I → X × X × X → Prop := fun l v =>
    v.1 ∈ A.link Q l i j ∧ v.2.1 ∈ A.link Q l i k ∧
      v.2.2 ∈ A.link Q l j k ∧ A.Edge i j k v.1 v.2.1 v.2.2
  have hLne : L.Nonempty := by
    by_contra h
    have hz : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp h
    simp only [hz,Finset.card_empty,Nat.cast_zero,mul_zero] at hsizeL
    exact (by norm_num : ¬ ((1 : ℝ) ≤ 0)) hsizeL
  have hsum : 1 < ∑ l ∈ L, event (prodWeight μ (prodWeight μ μ)) (E l) := by
    apply hsizeL.trans_lt
    calc
      error * (L.card : ℝ) = ∑ _l ∈ L, error := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ < _ := by
        apply Finset.sum_lt_sum
        · intro l hl
          exact (hlink l hl i hiK j hjK k hkK hij hik hjk).le
        · obtain ⟨l,hl⟩ := hLne
          exact ⟨l,hl,hlink l hl i hiK j hjK k hkK hij hik hjk⟩
  obtain ⟨v,l,hl,l',hl',hll,hv,hv'⟩ := exists_two_events
    (prodWeight μ (prodWeight μ μ))
    (isProbabilityWeight_prod hμ (isProbabilityWeight_prod hμ hμ)) L E hsum
  let t : T := (⟨l,hl⟩,⟨l',hl'⟩)
  let p := x t
  have hpi := (Finset.mem_filter.mp hi).2 t hll
  have hpj := (Finset.mem_filter.mp hj).2 t hll
  have hpk := (Finset.mem_filter.mp hk).2 t hll
  have heij := (Finset.mem_filter.mp hv.1).2
  have heik := (Finset.mem_filter.mp hv.2.1).2
  have hejk := (Finset.mem_filter.mp hv.2.2.1).2
  have heij' := (Finset.mem_filter.mp hv'.1).2
  have heik' := (Finset.mem_filter.mp hv'.2.1).2
  have hejk' := (Finset.mem_filter.mp hv'.2.2.1).2
  let f := fiveIndexEmbedding i j k l l' hij hik (hkl i hiK l hl) (hkl i hiK l' hl')
    hjk (hkl j hjK l hl) (hkl j hjK l' hl') (hkl k hkK l hl) (hkl k hkK l' hl') hll
  refine fiveWitness_of_ten_edges A f v.1 v.2.1 (Q i l) (Q i l')
    v.2.2 (Q j l) (Q j l') (Q k l) (Q k l') p
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact hv.2.2.2
  · exact (A.cycle l i j (Q i l) (Q j l) v.1).mp heij
  · exact (A.cycle l' i j (Q i l') (Q j l') v.1).mp heij'
  · exact (A.cycle l i k (Q i l) (Q k l) v.2.1).mp heik
  · exact (A.cycle l' i k (Q i l') (Q k l') v.2.1).mp heik'
  · exact hpi
  · exact (A.cycle l j k (Q j l) (Q k l) v.2.2).mp hejk
  · exact (A.cycle l' j k (Q j l') (Q k l') v.2.2).mp hejk'
  · exact hpj
  · exact hpk

end SingletonTransfer.Cherry.PairSystem
