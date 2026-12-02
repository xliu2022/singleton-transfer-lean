module

public import SingletonTransfer.Hypergraph.Blowup
public import SingletonTransfer.Hypergraph.EdgeDensity
public import SingletonTransfer.Palette.EmpiricalWeights

/-!
# Random finite clones and their ordinary densities

Sampling vertices with any probability weight gives actual finite clones.
The exact empirical-value identity supplies dense clones of every order
at least the arity, preserving all homomorphism-free conditions by projection.
-/

@[expose] public section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open Palette WeightedKernel

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

theorem uniformValue_le_one (G : KGraph k V) (hn : 0 < Fintype.card V) :
    G.uniformValue ≤ 1 :=
  (G.uniformValue_le_lagrangian hn).trans (lagrangian_le_one _)

theorem uniformValue_clone_fin (G : KGraph k V) {m : ℕ} (x : Fin m → V) :
    (G.clone x).uniformValue = weightedValue G.toPalette (empiricalWeight x) := by
  rw [uniformValue, toPalette_clone, Fintype.card_fin, weightedValue_clone,
    empiricalWeight_eq_pushWeight]
  rfl

/-- The mean is computed under the actual independent sampling law. -/
theorem mean_uniformValue_clone (G : KGraph k V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) (m : ℕ) :
    mean (piWeight (fun _ : Fin m => μ)) (fun x => (G.clone x).uniformValue) =
      (m.descFactorial k : ℝ) / (m : ℝ) ^ k * weightedValue G.toPalette μ := by
  simp_rw [uniformValue_clone_fin]
  exact mean_weightedValue_empiricalWeight G.toPalette G.toPalette_rainbow hμ m

theorem weightedValue_sub_choose_div_le_mean_clone (G : KGraph k V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) {m : ℕ} (hm : 0 < m) :
    weightedValue G.toPalette μ - (k.choose 2 : ℝ) / (m : ℝ) ≤
      mean (piWeight (fun _ : Fin m => μ)) (fun x => (G.clone x).uniformValue) := by
  simp_rw [uniformValue_clone_fin]
  exact weightedValue_sub_choose_div_le_mean_empirical G.toPalette G.toPalette_rainbow hμ hm

/-- Every strict weighted density lower bound is attained by a finite clone
of any prescribed order n≥k with n>0, in the standard edge normalization. -/
theorem exists_clone_density_gt (G : KGraph k V) {μ : V → ℝ}
    (hμ : IsProbabilityWeight μ) {a : ℝ} (ha : a < weightedValue G.toPalette μ)
    {n : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∃ x : Fin n → V, a < (G.clone x).edgeDensity := by
  classical
  have hf : 0 < (n.descFactorial k : ℝ) / (n : ℝ) ^ k :=
    div_pos (Nat.cast_pos.mpr (Nat.descFactorial_pos.mpr hkn))
      (pow_pos (Nat.cast_pos.mpr hn) _)
  have hmean : (n.descFactorial k : ℝ) / (n : ℝ) ^ k * a <
      mean (piWeight (fun _ : Fin n => μ)) (fun x => (G.clone x).uniformValue) := by
    rw [mean_uniformValue_clone G hμ n]
    exact mul_lt_mul_of_pos_left ha hf
  obtain ⟨x, _hx, hvalue⟩ := exists_pos_weight_of_lt_mean
    (isProbabilityWeight_pi (fun _ : Fin n => hμ)) hmean
  refine ⟨x, ?_⟩
  rw [(G.clone x).uniformValue_eq_edgeDensity_mul (by simpa using hkn)] at hvalue
  simp only [Fintype.card_fin] at hvalue
  have hvalue' : ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * a <
      ((n.descFactorial k : ℝ) / (n : ℝ) ^ k) * (G.clone x).edgeDensity := by
    convert hvalue using 1
    ring
  exact (mul_lt_mul_iff_right₀ hf).mp hvalue'

theorem exists_clone_density_gt_of_lagrangian (G : KGraph k V) [Nonempty V]
    {a : ℝ} (ha : a < lagrangian G.toPalette) {n : ℕ} (hn : 0 < n) (hkn : k ≤ n) :
    ∃ x : Fin n → V, a < (G.clone x).edgeDensity := by
  obtain ⟨μ, hμ, hopt⟩ := exists_weightedValue_eq_lagrangian G.toPalette
  exact exists_clone_density_gt G hμ (by simpa [hopt] using ha) hn hkn

end SingletonTransfer.KGraph
