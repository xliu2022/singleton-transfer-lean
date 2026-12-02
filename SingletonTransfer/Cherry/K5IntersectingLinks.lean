module

public import SingletonTransfer.Cherry.K5FiniteAveraging
public import SingletonTransfer.Cherry.K5FiveIndices

/-!
# Two intersecting pairs of inhabited links force all ten edges

The finite averaging argument keeps a common set of two columns for every
ordered pair of row indices, and then finds a double occurrence in the
remaining pair class.  Every edge of the resulting five-index witness is
spelled out below.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry.PairSystem

open WeightedKernel K5Averaging
open scoped BigOperators

universe u v
attribute [local instance] Classical.propDecidable
variable {I : Type u} {X : Type v} [DecidableEq I] [Fintype X]

omit [DecidableEq I] in
theorem link_inter_mass (A : PairSystem I X) (μ : X → ℝ)
    (Q R : I → I → X) (l m i j : I) :
    mass μ (A.link Q l i j ∩ A.link R m i j) =
      event μ (fun v => A.Edge l i j (Q i l) (Q j l) v ∧
        A.Edge m i j (R i m) (R j m) v) := by
  rw [event_eq_mass]
  apply congrArg (mass μ)
  ext v
  simp only [link, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and]

theorem exists_five_of_two_intersecting_links (A : PairSystem I X)
    (μ : X → ℝ) (hμ : Palette.IsProbabilityWeight μ)
    (K L M : Finset I) (Q R S : I → I → X) {δ : ℝ}
    (hδ : 0 ≤ δ) (hδone : δ ≤ 1)
    (hKL : Disjoint K L) (hKM : Disjoint K M) (hLM : Disjoint L M)
    (hM : M.Nonempty) (hK : 1 < δ * (K.card : ℝ))
    (hL : 2 ≤ δ ^ (K.card ^ 2) * (L.card : ℝ))
    (hinh : A.Inhabited K L M Q R S)
    (hQR : A.IntersectingLinks μ K L M Q R δ)
    (hQS : A.IntersectingLinks μ L K M (fun i j => Q j i) S δ) :
    Nonempty A.FiveWitness := by
  obtain ⟨m,hm⟩ := hM
  let T := K × K
  let P : T → I → X → Prop := fun t l v => t.1.val ≠ t.2.val →
    A.Edge l t.1.val t.2.val (Q t.1.val l) (Q t.2.val l) v ∧
    A.Edge m t.1.val t.2.val (R t.1.val m) (R t.2.val m) v
  have hP (t : T) (l : I) (hl : l ∈ L) : δ ≤ event μ (P t l) := by
    by_cases ht : t.1.val = t.2.val
    · have he : event μ (P t l) = 1 := by
        have hevent := event_congr μ (P := P t l) (Q := fun _ => True)
          (fun v => by simp only [P,ht,ne_eq,not_true_eq_false,false_implies])
        rw [hevent]
        simpa only [event,ite_true] using mean_const hμ 1
      rw [he]
      exact hδone
    · have hc := hQR l hl m hm t.1.val t.1.property t.2.val t.2.property ht
      rw [link_inter_mass] at hc
      exact hc.trans_eq (event_congr μ (fun v => by simp only [P,ne_eq,ht,not_false_eq_true,true_implies])).symm
  obtain ⟨x,hx⟩ := exists_common_columns μ hμ L P hδ hP
  let L' := L.filter (fun l => ∀ t, P t l (x t))
  have hL' : 2 ≤ (L'.card : ℝ) := by
    apply hL.trans
    simpa only [T,Fintype.card_prod,Fintype.card_coe,sq] using hx
  obtain ⟨l,hl,l',hl',hll⟩ := Finset.one_lt_card.mp
    (show 1 < L'.card by exact_mod_cast hL')
  have hlL : l ∈ L := (Finset.mem_filter.mp hl).1
  have hlL' : l' ∈ L := (Finset.mem_filter.mp hl').1
  let N : I → X → Prop := fun k y =>
    A.Edge k l l' (Q k l) (Q k l') y ∧ A.Edge m l l' (S l m) (S l' m) y
  have hN (k : I) (hk : k ∈ K) : δ ≤ event μ (N k) := by
    have hh := hQS k hk m hm l hlL l' hlL' hll
    rw [link_inter_mass] at hh
    exact hh
  have hsum : 1 < ∑ k ∈ K, event μ (N k) := by
    apply hK.trans_le
    calc
      δ * (K.card : ℝ) = ∑ _k ∈ K, δ := by
        simp only [Finset.sum_const,nsmul_eq_mul,mul_comm]
      _ ≤ _ := Finset.sum_le_sum (fun k hk => hN k hk)
  obtain ⟨y,k,hk,k',hk',hkk,hy,hy'⟩ := exists_two_events μ hμ K N hsum
  let t : T := (⟨k,hk⟩,⟨k',hk'⟩)
  let p := x t
  have hpl := (Finset.mem_filter.mp hl).2 t hkk
  have hpl' := (Finset.mem_filter.mp hl').2 t hkk
  have hkl (a : I) (ha : a ∈ K) (b : I) (hb : b ∈ L) : a ≠ b := by
    intro hab
    subst b
    exact Finset.disjoint_left.mp hKL ha hb
  have hkm (a : I) (ha : a ∈ K) : a ≠ m := by
    intro ham
    subst a
    exact Finset.disjoint_left.mp hKM ha hm
  have hlm (a : I) (ha : a ∈ L) : a ≠ m := by
    intro ham
    subst a
    exact Finset.disjoint_left.mp hLM ha hm
  let f := fiveIndexEmbedding k k' l l' m hkk
    (hkl k hk l hlL) (hkl k hk l' hlL') (hkm k hk)
    (hkl k' hk' l hlL) (hkl k' hk' l' hlL') (hkm k' hk')
    hll (hlm l hlL) (hlm l' hlL')
  refine fiveWitness_of_ten_edges A f p (Q k l) (Q k l') (R k m)
    (Q k' l) (Q k' l') (R k' m) y (S l m) (S l' m)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact (A.cycle l k k' (Q k l) (Q k' l) p).mp hpl.1
  · exact (A.cycle l' k k' (Q k l') (Q k' l') p).mp hpl'.1
  · exact (A.cycle m k k' (R k m) (R k' m) p).mp hpl.2
  · exact hy.1
  · exact hinh k hk l hlL m hm
  · exact hinh k hk l' hlL' m hm
  · exact hy'.1
  · exact hinh k' hk' l hlL m hm
  · exact hinh k' hk' l' hlL' m hm
  · exact (A.cycle m l l' (S l m) (S l' m) y).mp hy.2

end SingletonTransfer.Cherry.PairSystem
