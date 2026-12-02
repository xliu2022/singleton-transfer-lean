module

public import SingletonTransfer.Hypergraph.Codegree
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Tactic.Linarith

/-! A finite weighted extension count. All pairs and all exceptional vertices
are explicit; the additive error is the cardinality of the embedded seed. -/

@[expose] public section

namespace SingletonTransfer.F32

open ThreeGraph
open scoped BigOperators

universe u v
variable {V : Type u} {I : Type v} [DecidableEq V] [Fintype V] [Fintype I]

def linkLoad (G : ThreeGraph V) (p : I → V × V) (w : I → ℝ) (z : V) : ℝ :=
  ∑ i, if G.Edge (p i).1 (p i).2 z then w i else 0

omit [Fintype V] in
theorem linkLoad_le_sum (G : ThreeGraph V) (p : I → V × V) (w : I → ℝ)
    (hw : ∀ i, 0 ≤ w i) (z : V) : linkLoad G p w z ≤ ∑ i, w i := by
  apply Finset.sum_le_sum
  intro i _
  split_ifs <;> simp_all

theorem sum_linkLoad (G : ThreeGraph V) (p : I → V × V) (w : I → ℝ) :
    ∑ z, linkLoad G p w z = ∑ i, w i * G.codegree (p i).1 (p i).2 := by
  classical
  simp only [linkLoad]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  simp only [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
    ThreeGraph.codegree, ThreeGraph.neighbors]
  ring

theorem weighted_extension_bound (G : ThreeGraph V) (p : I → V × V) (w : I → ℝ)
    (hp : ∀ i, (p i).1 ≠ (p i).2) (hw : ∀ i, 0 ≤ w i)
    (S : Finset V) {δ C : ℝ} (hC : 0 ≤ C) (hG : G.HasMinCodegree δ)
    (hout : ∀ z, z ∉ S → linkLoad G p w z ≤ C) :
    δ * (∑ i, w i) ≤ C * Fintype.card V + S.card * (∑ i, w i) := by
  classical
  calc
    δ * (∑ i, w i) = ∑ i, w i * δ := by rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intros; ring
    _ ≤ ∑ i, w i * G.codegree (p i).1 (p i).2 := by
      apply Finset.sum_le_sum
      intro i _
      exact mul_le_mul_of_nonneg_left (hG _ _ (hp i)) (hw i)
    _ = ∑ z, linkLoad G p w z := (sum_linkLoad G p w).symm
    _ ≤ ∑ z, (C + if z ∈ S then ∑ i, w i else 0) := by
      apply Finset.sum_le_sum
      intro z _
      by_cases hz : z ∈ S
      · simp only [hz, ite_true]
        exact (linkLoad_le_sum G p w hw z).trans (le_add_of_nonneg_left hC)
      · simpa [hz] using hout z hz
    _ = _ := by simp [Finset.sum_add_distrib, mul_comm]

theorem eventually_weighted_surplus {d C W h : ℝ} (hW : 0 < d*W-C) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → C*n+h*W < d*n*W := by
  obtain ⟨N,hN⟩ := exists_nat_gt (h*W/(d*W-C))
  refine ⟨N, fun n hn => ?_⟩
  have hlt : h*W/(d*W-C) < (n:ℝ) := hN.trans_le (by exact_mod_cast hn)
  have := (div_lt_iff₀ hW).mp hlt
  nlinarith

end SingletonTransfer.F32
