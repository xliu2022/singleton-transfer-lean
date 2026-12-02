module

public import SingletonTransfer.Hypergraph.GeneralCodegreeClone
public import SingletonTransfer.Density.SamplingPrefixExistence

/-! Minimum codegree implies every test avoiding one position, with the exact collision error. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open TestSystem SamplingProbability Finset
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]

theorem HasMinCodegree.testDense_of_avoids (G : KGraph k V) (f : Fin k)
    {S : TestSystem k} (hf : Avoids S f) {d : ℝ} (hd1 : d ≤ 1)
    (hG : G.HasMinCodegree (d*Fintype.card V)) :
    G.TestDense S d (((k-1 : ℕ) : ℝ)^2/Fintype.card V) := by
  classical
  intro Q
  let K := prefixDomain S Q f hf
  let B : Finset (OtherPositions f → V) := univ.filter fun x => ¬ Function.Injective x
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hbad : (B.card : ℝ) ≤ (((k-1 : ℕ) : ℝ)^2/Fintype.card V)*
      (Fintype.card V : ℝ)^(k-1) := by
    have h : finiteProb (fun x : OtherPositions f → V => ¬ Function.Injective x) ≤
        ((k-1 : ℕ) : ℝ)^2/Fintype.card V := by
      have h' := finiteProb_noninjective_le (J := OtherPositions f) (V := V)
      simp only [card_otherPositions] at h'
      convert h' using 1; exact finiteProb_instances _ _ _ _ _
    simp only [finiteProb,Fintype.card_fun,card_otherPositions,Nat.cast_pow] at h
    exact (div_le_iff₀ (pow_pos hn _)).mp h
  have hpoint (x : OtherPositions f → V) : d*Fintype.card V ≤
      ((G.completions f x).card : ℝ) + if Function.Injective x then (0 : ℝ) else (Fintype.card V : ℝ) := by
    by_cases hx : Function.Injective x
    · rw [ite_eq_left hx,add_zero]
      exact (hasMinCodegree_iff_completions G f _).mp hG x hx
    · rw [ite_eq_right hx]
      have h := mul_le_mul_of_nonneg_right hd1 hn.le
      have hc : (0 : ℝ) ≤ (G.completions f x).card := Nat.cast_nonneg _
      linarith
  have hsum : d*Fintype.card V*(K.card : ℝ) ≤
      (∑ x ∈ K, ((G.completions f x).card : ℝ)) +
        (Fintype.card V : ℝ)*((K.filter fun x => ¬ Function.Injective x).card : ℝ) := by
    have h := sum_le_sum (s := K) (fun x _ => hpoint x)
    simpa only [sum_add_distrib,sum_ite,sum_const,sum_const_zero,nsmul_eq_mul,mul_comm,
      add_zero,zero_mul,zero_add] using h
  have hBK : (K.filter fun x => ¬ Function.Injective x).card ≤ B.card := by
    apply card_le_card
    intro x hx
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hx).2⟩
  have hBN : (Fintype.card V : ℝ)*((K.filter fun x => ¬ Function.Injective x).card : ℝ) ≤
      (((k-1 : ℕ) : ℝ)^2/Fintype.card V)*(Fintype.card V : ℝ)^k := by
    have hk : k-1+1 = k := by have := f.isLt; omega
    calc
      _ ≤ (Fintype.card V : ℝ)*(B.card : ℝ) :=
        mul_le_mul_of_nonneg_left (by exact_mod_cast hBK) hn.le
      _ ≤ (Fintype.card V : ℝ)*
          ((((k-1 : ℕ) : ℝ)^2/Fintype.card V)*(Fintype.card V : ℝ)^(k-1)) :=
        mul_le_mul_of_nonneg_left hbad hn.le
      _ = _ := by
        have hp : (Fintype.card V : ℝ)^k = (Fintype.card V : ℝ)^(k-1)*(Fintype.card V : ℝ) := by
          conv_lhs => rw [← hk,pow_succ]
        rw [hp]
        ring
  rw [card_domain_eq Q f hf,G.edgeCount_eq_sum_completions Q f hf,
    Nat.cast_mul,Nat.cast_sum]
  change d*((Fintype.card V : ℝ)*(K.card : ℝ)) - _ ≤ _
  nlinarith only [hsum,hBN]

end SingletonTransfer.KGraph
