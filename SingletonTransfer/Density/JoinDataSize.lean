module

public import SingletonTransfer.Density.OneFreeIndependent
public import Mathlib.Algebra.BigOperators.Option

/-! # Quantitative size of the forbidden-family-free part of a join partition -/

@[expose] public section

namespace SingletonTransfer.KGraph

open TestSystem
open scoped BigOperators

universe u v w z

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  {V : Type w} [Fintype V] [DecidableEq V]
  {A : Type z} [Fintype A] [DecidableEq A]
  {F : ∀ i, KGraph k (C i)} {G : KGraph k V}

def JoinPartition.fiber (P : JoinPartition F G A) (a : Option A) : Finset V :=
  Finset.univ.filter fun v => P.color v = a

theorem JoinPartition.fiber_card_sum (P : JoinPartition F G A) :
    (P.fiber none).card + ∑ a : A, (P.fiber (some a)).card = Fintype.card V := by
  have h := Finset.card_eq_sum_card_fiberwise (f := P.color)
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset (Option A)))
    (fun _ _ => Finset.mem_univ _)
  simpa only [Finset.card_univ, Fintype.sum_option, JoinPartition.fiber] using h.symm

theorem JoinPartition.fiber_card_sum_real (P : JoinPartition F G A) :
    ((P.fiber none).card : ℝ) + ∑ a : A, ((P.fiber (some a)).card : ℝ) =
      Fintype.card V := by
  exact_mod_cast P.fiber_card_sum

/-- Small test error forces enough vertices into the actual data part. -/
theorem JoinPartition.data_card_lower (P : JoinPartition F G A)
    {S : TestSystem k} {d η ε : ℝ} (hG : G.TestDense S d η)
    (hd : d ≤ 1) (hε : 0 < ε) (hη : η ≤ ε ^ k)
    (hn : 0 < Fintype.card V) (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    (1 - (Fintype.card A : ℝ) * (1 - d + ε)) * Fintype.card V ≤
      (P.fiber none).card := by
  have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have hpart (a : A) : ((P.fiber (some a)).card : ℝ) ≤
      (1 - d + ε) * Fintype.card V := by
    apply (div_le_iff₀ hn').mp
    exact hG.independent_fraction_le hd hε hη _ (P.independent_fiber a) hn f hf hc
  have hsum := Finset.sum_le_sum (fun (a : A) (_ : a ∈ Finset.univ) => hpart a)
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at hsum
  have htotal := P.fiber_card_sum_real
  nlinarith

end SingletonTransfer.KGraph
