module

public import SingletonTransfer.Constructions.RootCapacity
public import SingletonTransfer.Transforms.TernaryMassUniqueness

/-!
# The root variance term in the joint collision deficit

The loss in the two-root summand is exactly the squared distance from equal
root weights.  Keeping that loss while balancing every other summand gives
the explicit variance term for every uniformity, not just for triples.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators

namespace RootBalance

theorem elementary_one_eq_sum {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) : elementary s 1 w = ∑ i ∈ s, w i := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ι).powersetCard 1 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [elementary, he]
  | @insert a s ha ih =>
    rw [show 1 = 0 + 1 by rfl, elementary_insert_succ _ _ _ ha,
      elementary_zero, mul_one, Finset.sum_insert ha, ih]
    ring

theorem twice_elementary_two {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (w : ι → ℝ) :
    2 * elementary s 2 w = (∑ i ∈ s, w i)^2 - ∑ i ∈ s, w i^2 := by
  induction s using Finset.induction_on with
  | empty =>
    have he : (∅ : Finset ι).powersetCard 2 = ∅ := Finset.powersetCard_eq_empty.mpr (by simp)
    simp [elementary, he]
  | @insert a s ha ih =>
    rw [show 2 = 1 + 1 by rfl, elementary_insert_succ _ _ _ ha,
      elementary_one_eq_sum, Finset.sum_insert ha, Finset.sum_insert ha]
    norm_num only at *
    nlinarith only [ih]

end RootBalance

namespace Palette

theorem distinctMass_two_eq (q : ℕ) (b : Fin q → ℝ) :
    distinctMass q 2 b = (∑ i, b i)^2 - ∑ i, b i^2 := by
  rw [distinctMass_eq_factorial_elementary]
  norm_num only [Nat.factorial]
  exact RootBalance.twice_elementary_two Finset.univ b

/-- Exact identity for the second root coefficient; no positivity is required. -/
theorem distinctMass_two_variance (q : ℕ) (hq : 0 < q) (b : Fin q → ℝ) :
    distinctMass q 2 (fun _ => (∑ i, b i) / (q : ℝ)) - distinctMass q 2 b =
      ∑ i, (b i - (∑ j, b j) / (q : ℝ))^2 := by
  rw [distinctMass_two_eq, distinctMass_two_eq, sum_centered_root_squares q hq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  field_simp
  ring

/-- The two-root variance survives the balancing of all other root counts. -/
theorem rootPolynomial_add_variance_le_bernstein (q k : ℕ) (hq : 0 < q)
    (hk : 2 ≤ k) (b : Fin q → ℝ) (hb : ∀ i, 0 ≤ b i)
    {s : ℝ} (hsum : ∑ i, b i = s) (hs : s ≤ 1) :
    rootPolynomial q k (1 - s) b +
      (k.choose 2 : ℝ) * (1 - s)^(k - 2) * ∑ i, (b i - s / (q : ℝ))^2 ≤
        bernstein q k s := by
  let c : Fin q → ℝ := fun _ => s / (q : ℝ)
  let Δ : ℕ → ℝ := fun j => (k.choose j : ℝ) *
    (distinctMass q j c - distinctMass q j b) * (1 - s)^(k-j)
  have hΔ (j : ℕ) : 0 ≤ Δ j := by
    have hmass := distinctMass_le_uniform q j hq b hb
    rw [hsum, ← distinctMass_const] at hmass
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hmass))
      (pow_nonneg (sub_nonneg.mpr hs) _)
  have hsumΔ : (∑ j ∈ Finset.range (k + 1), Δ j) =
      bernstein q k s - rootPolynomial q k (1 - s) b := by
    rw [← rootPolynomial_uniform q k s, rootPolynomial_eq_sum, rootPolynomial_eq_sum,
      ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro j _
    dsimp [Δ, c]
    ring
  have htwo : Δ 2 = (k.choose 2 : ℝ) * (1 - s)^(k - 2) *
      ∑ i, (b i - s / (q : ℝ))^2 := by
    have hvar := distinctMass_two_variance q hq b
    rw [hsum] at hvar
    dsimp [Δ, c]
    rw [hvar]
    ring
  have hle := Finset.single_le_sum (fun j (_ : j ∈ Finset.range (k+1)) => hΔ j)
    (show 2 ∈ Finset.range (k+1) from Finset.mem_range.mpr (by omega))
  rw [hsumΔ, htwo] at hle
  linarith

/-- A full extension already pays the root variance before data collisions are removed. -/
theorem weightedValue_rootExtension_add_variance_le_objective
    {V : Type*} [Fintype V] (P : Palette k V) (q : ℕ) (hq : 0 < q) (hk : 2 ≤ k)
    {w : V ⊕ Fin q → ℝ} (hw : IsProbabilityWeight w) {a : ℝ}
    (hdata : lagrangian P ≤ a) :
    weightedValue (P.rootExtension q) w +
      (k.choose 2 : ℝ) * (1 - ∑ i, w (Sum.inr i))^(k - 2) *
        ∑ i, (w (Sum.inr i) - (∑ j, w (Sum.inr j)) / (q : ℝ))^2 ≤
      phiObjective q k a (∑ i, w (Sum.inr i)) := by
  let s : ℝ := ∑ i, w (Sum.inr i)
  have hd0 : 0 ≤ ∑ v : V, w (Sum.inl v) :=
    Finset.sum_nonneg fun v _ => hw.1 (Sum.inl v)
  have ht : (∑ v : V, w (Sum.inl v)) + s = 1 := by
    simpa only [Fintype.sum_sum_type] using hw.2
  have hs : s ≤ 1 := by linarith
  have hd : (∑ v : V, w (Sum.inl v)) = 1 - s := by linarith
  have hr := rootPolynomial_add_variance_le_bernstein q k hq hk (w ∘ Sum.inr)
    (fun i => hw.1 (Sum.inr i)) (s := s) rfl hs
  have hv := weightedValue_le_lagrangian_mul_mass_pow P (by omega : 0 < k)
    (fun v => hw.1 (Sum.inl v))
  have hcap := mul_le_mul_of_nonneg_right hdata (pow_nonneg hd0 k)
  rw [hd] at hv hcap
  rw [weightedValue_rootExtension_eq, hd]
  unfold phiObjective
  change rootPolynomial q k (1-s) (w ∘ Sum.inr) - (1-s)^k +
    weightedValue P (w ∘ Sum.inl) + _ ≤ bernstein q k s - (1-a)*(1-s)^k
  dsimp only [Function.comp_def, s] at hr hv hcap ⊢
  nlinarith only [hr, hv, hcap]

end Palette
end SingletonTransfer
