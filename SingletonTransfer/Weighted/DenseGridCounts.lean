module

public import SingletonTransfer.Weighted.DenseBox
public import SingletonTransfer.Regularity.TypeMapCollisions

/-!
# Positive counts of actual complete injective grids

Finite Jensen gives the homomorphism count.  The birthday bound removes all
global vertex collisions, so the remaining grids have disjoint coordinate sets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {d L n : ℕ}

def injectiveBoxes (R : Finset (Fin d → Fin n)) (L : ℕ) :
    Finset (Fin d × Fin L → Fin n) :=
  Finset.univ.filter fun x => Function.Injective x ∧ IsBox R (Function.curry x)

@[simp] theorem mem_injectiveBoxes {R : Finset (Fin d → Fin n)}
    {x : Fin d × Fin L → Fin n} :
    x ∈ injectiveBoxes R L ↔ Function.Injective x ∧ IsBox R (Function.curry x) := by
  simp [injectiveBoxes]

theorem injectiveBoxes_density_lower {δ : ℝ} (hn : 0 < n) (hδ : 0 ≤ δ)
    (R : Finset (Fin d → Fin n)) (hdense : δ * (n : ℝ) ^ d ≤ R.card) :
    δ ^ (L ^ d) - ((d * L).choose 2 : ℝ) / n ≤
      ((injectiveBoxes R L).card : ℝ) / (n : ℝ) ^ (d * L) := by
  let μ := uniformFinWeight n
  let ω := piWeight (fun _ : Fin d × Fin L => μ)
  have hμ : Palette.IsProbabilityWeight μ := isProbabilityWeight_uniformFinWeight hn
  have hω : Palette.IsProbabilityWeight ω := isProbabilityWeight_pi (fun _ => hμ)
  have hmean : δ ≤ mean (piWeight (fun _ : Fin d => μ)) (indicator R) := by
    rw [mean_uniform_indicator]
    exact (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hn) d)).mpr hdense
  have hindicator (x : Fin d → Fin n) : 0 ≤ indicator R x := by
    unfold indicator
    split <;> norm_num
  have hbox : δ ^ (L ^ d) ≤ boxMean L μ (indicator R) :=
    (pow_le_pow_left₀ hδ hmean _).trans (pow_mean_le_boxMean hμ _ hindicator L)
  have hboxeq : boxMean L μ (indicator R) =
      mean ω (fun x => if IsBox R (Function.curry x) then 1 else 0) := by
    unfold boxMean
    rw [show boxValue (indicator R) =
      (fun x : Fin d → Fin L → Fin n => if IsBox R x then 1 else 0) from
        funext (boxValue_indicator R)]
    exact mean_nested_pi_uncurry μ (fun x => if IsBox R (Function.curry x) then 1 else 0)
  have hpoint (x : Fin d × Fin L → Fin n) :
      (if IsBox R (Function.curry x) then (1 : ℝ) else 0) ≤
        indicator (injectiveBoxes R L) x + (if Function.Injective x then 0 else 1) := by
    by_cases hb : IsBox R (Function.curry x) <;>
      by_cases hi : Function.Injective x <;>
      simp [indicator, mem_injectiveBoxes, hb, hi]
  have hupper := mean_mono hω.1 hpoint
  rw [mean_add] at hupper
  have hgood : mean ω (indicator (injectiveBoxes R L)) =
      ((injectiveBoxes R L).card : ℝ) / (n : ℝ) ^ (d * L) := by
    simpa only [Fintype.card_prod, Fintype.card_fin] using
      Regularity.PartiteComplex.mean_uniform_indicator_positions (injectiveBoxes R L)
  have hbad : mean ω (fun x => if Function.Injective x then 0 else 1) ≤
      ((d * L).choose 2 : ℝ) / n := by
    convert (mean_noninjective_le_choose (A := Fin d × Fin L) hμ
      (by positivity : (0 : ℝ) ≤ 1 / n) (fun _ => le_rfl)) using 1
    · congr 1
      funext x
      split_ifs <;> rfl
    · simp only [Fintype.card_prod, Fintype.card_fin, mul_one_div]
  rw [hboxeq] at hbox
  rw [hgood] at hupper
  linarith

/-- Positive relation density yields positive labelled injective grid density,
with all numerical choices preceding the actual finite relation. -/
theorem exists_dense_grid_count (d L : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ R : Finset (Fin d → Fin n),
        δ * (n : ℝ) ^ d ≤ R.card →
          ρ * (n : ℝ) ^ (d * L) ≤ ((injectiveBoxes R L).card : ℝ) := by
  let ρ := δ ^ (L ^ d) / 2
  have hρ : 0 < ρ := half_pos (pow_pos hδ _)
  obtain ⟨N, hN⟩ := exists_nat_gt (((d * L).choose 2 : ℝ) / ρ + 1)
  have hNpos : 0 < N := by
    have hn : (0 : ℝ) ≤ ((d * L).choose 2 : ℝ) / ρ :=
      div_nonneg (Nat.cast_nonneg _) hρ.le
    exact_mod_cast (show (0 : ℝ) < N by linarith)
  refine ⟨ρ, hρ, N, hNpos, ?_⟩
  intro n hn R hdense
  have hnpos : 0 < n := hNpos.trans_le hn
  have hratio : ((d * L).choose 2 : ℝ) / ρ < n := by
    have hnn : (N : ℝ) ≤ n := Nat.cast_le.mpr hn
    linarith
  have hsmall : ((d * L).choose 2 : ℝ) / n ≤ ρ := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hnpos)).mpr
    have h := (div_lt_iff₀ hρ).mp hratio
    nlinarith
  have hcount := injectiveBoxes_density_lower (L := L) hnpos hδ.le R hdense
  apply (le_div_iff₀ (pow_pos (Nat.cast_pos.mpr hnpos) (d * L))).mp
  dsimp [ρ] at *
  linarith

end SingletonTransfer.WeightedKernel
