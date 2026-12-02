module

public import SingletonTransfer.Hypergraph.FullBlockTest
public import SingletonTransfer.Density.SamplingPrefixExistence

/-! A full-block test directly bounds the proportion of all low-degree prefixes. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open TestSystem SamplingProbability Finset
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V] [Nonempty V]

theorem TestDense.fullBlock_bad_prefix_bound (G : KGraph k V) (f : Fin k)
    {d η ε : ℝ} (hG : G.TestDense (fullBlock f) d η) (hε : 0 < ε) :
    finiteProb (fun x : OtherPositions f → V =>
      ¬ (d-ε)*Fintype.card V ≤ (G.completions f x).card) ≤ η/ε := by
  classical
  let K : Finset (OtherPositions f → V) := univ.filter fun x =>
    ¬ (d-ε)*Fintype.card V ≤ (G.completions f x).card
  have hs : (∑ x ∈ K, ((G.completions f x).card : ℝ)) ≤
      (d-ε)*Fintype.card V*(K.card : ℝ) := by
    calc
      _ ≤ ∑ _x ∈ K, (d-ε)*Fintype.card V := sum_le_sum fun x hx =>
        (lt_of_not_ge (mem_filter.mp hx).2).le
      _ = _ := by simp only [sum_const,nsmul_eq_mul]; ring
  have hd := hG (fullBlockRelations f K)
  rw [domain_card_fullBlockRelations,edgeCount_fullBlockRelations,
    Nat.cast_mul,Nat.cast_sum] at hd
  have hbound : ε*((Fintype.card V : ℝ)*(K.card : ℝ)) ≤
      η*(Fintype.card V : ℝ)^k := by nlinarith only [hd,hs]
  let p := finiteProb (fun x : OtherPositions f → V =>
    ¬ (d-ε)*Fintype.card V ≤ (G.completions f x).card)
  have hn : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr Fintype.card_pos
  have hcount : (K.card : ℝ) = p*(Fintype.card V : ℝ)^(k-1) := by
    dsimp only [p,finiteProb,K]
    rw [Fintype.card_fun,card_otherPositions,Nat.cast_pow,
      div_mul_cancel₀ _ (pow_ne_zero _ hn.ne')]
  have hk : k-1+1 = k := by have := f.isLt; omega
  have hpower : (Fintype.card V : ℝ)^k =
      (Fintype.card V : ℝ)*(Fintype.card V : ℝ)^(k-1) := by
    conv_lhs => rw [← hk,pow_succ]
    ring
  have hscaled : (ε*p)*(Fintype.card V : ℝ)^k ≤
      η*(Fintype.card V : ℝ)^k := by
    rw [hcount,hpower] at hbound
    rw [hpower]
    nlinarith only [hbound]
  have hp : ε*p ≤ η := (mul_le_mul_iff_left₀ (pow_pos hn k)).mp hscaled
  exact (le_div_iff₀ hε).mpr (by simpa only [mul_comm] using hp)

end SingletonTransfer.KGraph
