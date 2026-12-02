module

public import SingletonTransfer.Palette.CliqueSampling
public import SingletonTransfer.Weighted.CliqueMarginals

/-!
# Exact clique marginals

The palette conditional-degree hypothesis gives the fixed-color sampling
bound with the exact k! * choose(n,k) coefficient. Finite convex separation
and cyclic averaging then give an actual probability distribution whose
marginal at every ordered position is the original weight.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

attribute [local instance] Classical.propDecidable

universe v
variable {k n : ℕ} {V : Type v} [Fintype V]

/-- The manuscript's exact clique-marginal lemma, including zero-weight colors.
The distribution is on all ordered tuples and vanishes outside actual complete
symmetric rainbow cliques. The ambient manuscript has k ≥ 3; k ≥ 2 suffices. -/
theorem exists_exact_clique_marginals (P : Palette k V) (hP : P.Rainbow)
    (hk : 2 ≤ k) (hkn : k ≤ n) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {δ : ℝ}
    (hdeg : ∀ x, 0 < μ x →
      1 - δ ≤ (1 / (k : ℝ)) * ∑ s, conditionalDegree P μ s x)
    (hsmall : (k.factorial : ℝ) * (n : ℝ) * (n.choose k : ℝ) * δ < 1) :
    ∃ ν : (Fin n → V) → ℝ, IsProbabilityWeight ν ∧
      (∀ t, ν t ≠ 0 → Function.Injective t ∧ IsCompleteTuple P t) ∧
      ∀ i x, (∑ t, if t i = x then ν t else 0) = μ x := by
  classical
  have hk0 : 0 < k := by omega
  have hn0 : 0 < n := hk0.trans_le hkn
  have hkr : (0 : ℝ) < k := Nat.cast_pos.mpr hk0
  have htotal (x : V) (hx : 0 < μ x) : (k : ℝ) * (1 - δ) ≤ totalDegree P μ x := by
    have hd : 1 - δ ≤ totalDegree P μ x / (k : ℝ) := by
      simpa only [totalDegree, one_div, div_eq_mul_inv, mul_comm, mul_one] using hdeg x hx
    have h := (le_div_iff₀ hkr).mp hd
    simpa only [mul_comm] using h
  let i : Fin n := ⟨0, hn0⟩
  obtain ⟨ν, hν, hsupport, hmarg⟩ := WeightedKernel.exists_exact_marginals hn0 hμ
    (completeTuples P n) (completeTuples_comp P) i
    (fun x hx => fixedSuccess_completeTuples_gt P hk0 hμ htotal hsmall i x hx)
  refine ⟨ν, hν, ?_, hmarg⟩
  intro t ht
  have hmem : t ∈ completeTuples P n := by
    by_contra hn
    exact ht (hsupport t hn)
  have hc := (mem_completeTuples P t).mp hmem
  exact ⟨hc.injective hP hk hkn, hc⟩

/-- Positive colors of any optimal weighting satisfy the required degree
condition by stationarity, so only the numerical clique-size condition remains. -/
theorem exists_exact_clique_marginals_of_optimal (P : Palette k V) (hP : P.Rainbow)
    (hk : 2 ≤ k) (hkn : k ≤ n) {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (hopt : weightedValue P μ = lagrangian P)
    (hsmall : (k.factorial : ℝ) * (n : ℝ) * (n.choose k : ℝ) *
      (1 - lagrangian P) < 1) :
    ∃ ν : (Fin n → V) → ℝ, IsProbabilityWeight ν ∧
      (∀ t, ν t ≠ 0 → Function.Injective t ∧ IsCompleteTuple P t) ∧
      ∀ i x, (∑ t, if t i = x then ν t else 0) = μ x := by
  apply exists_exact_clique_marginals P hP hk hkn hμ (δ := 1 - lagrangian P) ?_ hsmall
  intro x hx
  rw [average_conditionalDegree_eq_lagrangian P (by omega) hμ hopt hx]
  linarith

end SingletonTransfer.Palette
