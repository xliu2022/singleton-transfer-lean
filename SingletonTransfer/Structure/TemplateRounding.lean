module

public import SingletonTransfer.Structure.FiniteTemplates
public import SingletonTransfer.Palette.CountsUniformProjection

/-! Fixed templates have genuine realizations at every prescribed order. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Palette WeightedKernel Filter
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

namespace FiniteWeightedTemplate

variable {k : ℕ}

def floorCount (T : FiniteWeightedTemplate k) (n : ℕ) (i : Fin T.classCount) : ℕ :=
  ⌊T.weight i * n⌋₊

theorem sum_floorCount_le (T : FiniteWeightedTemplate k) (n : ℕ) :
    ∑ i, T.floorCount n i ≤ n := by
  have h : (∑ i, T.floorCount n i : ℝ) ≤ n := by
    calc
      _ ≤ ∑ i, T.weight i * n := Finset.sum_le_sum fun i _ =>
        Nat.floor_le (mul_nonneg (T.positive i).le (Nat.cast_nonneg n))
      _ = n := by rw [← Finset.sum_mul, T.sum_one, one_mul]
  exact_mod_cast h

/-- Round each class down, then assign the remaining vertices to class zero. -/
def roundedCount (T : FiniteWeightedTemplate k) (n : ℕ) (i : Fin T.classCount) : ℕ :=
  T.floorCount n i + if i = ⟨0, T.classCount_pos⟩ then n - ∑ j, T.floorCount n j else 0

theorem sum_roundedCount (T : FiniteWeightedTemplate k) (n : ℕ) :
    ∑ i, T.roundedCount n i = n := by
  simp only [roundedCount, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  exact Nat.add_sub_of_le (T.sum_floorCount_le n)

theorem leftover_le (T : FiniteWeightedTemplate k) (n : ℕ) :
    n - ∑ i, T.floorCount n i ≤ T.classCount := by
  have hlow : (n : ℝ) - T.classCount ≤ ∑ i, (T.floorCount n i : ℝ) := by
    calc
      _ = ∑ i, (T.weight i * n - 1) := by
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, T.sum_one]
        simp
      _ ≤ _ := Finset.sum_le_sum fun i _ => (Nat.sub_one_lt_floor (T.weight i * n)).le
  have hcast : ((n - ∑ i, T.floorCount n i : ℕ) : ℝ) ≤ T.classCount := by
    rw [Nat.cast_sub (T.sum_floorCount_le n), Nat.cast_sum]
    linarith only [hlow]
  exact_mod_cast hcast

theorem roundedCount_error (T : FiniteWeightedTemplate k) (n : ℕ) (i : Fin T.classCount) :
    |(T.roundedCount n i : ℝ) - T.weight i * n| ≤ T.classCount + 1 := by
  have hlo := (Nat.sub_one_lt_floor (T.weight i * n)).le
  have hhi := Nat.floor_le (mul_nonneg (T.positive i).le (Nat.cast_nonneg n))
  have hleft : ((n - ∑ j, T.floorCount n j : ℕ) : ℝ) ≤ T.classCount :=
    Nat.cast_le.mpr (T.leftover_le n)
  have hc0 : (0 : ℝ) ≤ T.classCount := Nat.cast_nonneg _
  have hl0 : (0 : ℝ) ≤ (n - ∑ j, T.floorCount n j : ℕ) := Nat.cast_nonneg _
  unfold roundedCount
  split_ifs
  · rw [Nat.cast_add]
    change |(T.floorCount n i : ℝ) + _ - T.weight i * n| ≤ _
    change T.weight i * n - 1 ≤ (T.floorCount n i : ℝ) at hlo
    change (T.floorCount n i : ℝ) ≤ T.weight i * n at hhi
    exact abs_le.mpr ⟨by linarith only [hlo, hc0, hl0], by linarith only [hhi, hleft]⟩
  · simp only [add_zero]
    change T.weight i * n - 1 ≤ (T.floorCount n i : ℝ) at hlo
    change (T.floorCount n i : ℝ) ≤ T.weight i * n at hhi
    exact abs_le.mpr ⟨by linarith only [hlo, hc0], by linarith only [hhi, hc0]⟩

/-- A concrete assignment realizing any prescribed class counts. -/
def labelOfCounts {m n : ℕ} (c : Fin m → ℕ) (hc : ∑ i, c i = n) : Fin n → Fin m :=
  countsProjection c ∘ (finCongr (show n = Fintype.card (Σ i, Fin (c i)) by
    simpa only [Fintype.card_sigma, Fintype.card_fin] using hc.symm))

theorem pushWeight_labelOfCounts {m n : ℕ} (c : Fin m → ℕ) (hc : ∑ i, c i = n) :
    pushWeight (labelOfCounts c hc) (uniformFinWeight n) = fun i => (c i : ℝ) / n := by
  unfold labelOfCounts
  rw [pushWeight_comp]
  have he := pushWeight_equiv_uniform
    (finCongr (show n = Fintype.card (Σ i, Fin (c i)) by
      simpa only [Fintype.card_sigma, Fintype.card_fin] using hc.symm))
  simp only [Fintype.card_fin] at he
  change pushWeight _ (uniformFinWeight n) =
    uniformFinWeight (Fintype.card (Σ i, Fin (c i))) at he
  rw [he, pushWeight_countsProjection_uniform, hc]

def canonicalLabel (T : FiniteWeightedTemplate k) (n : ℕ) : Fin n → Fin T.classCount :=
  labelOfCounts (T.roundedCount n) (T.sum_roundedCount n)

def realization (T : FiniteWeightedTemplate k) (n : ℕ) : KGraph k (Fin n) :=
  T.realize (T.canonicalLabel n)

theorem canonicalLabel_proportions (T : FiniteWeightedTemplate k) (n : ℕ) :
    pushWeight (T.canonicalLabel n) (uniformFinWeight n) =
      fun i => (T.roundedCount n i : ℝ) / n :=
  pushWeight_labelOfCounts _ _

theorem tendsto_canonicalLabel_proportions (T : FiniteWeightedTemplate k) (i : Fin T.classCount) :
    Tendsto (fun n => pushWeight (T.canonicalLabel n) (uniformFinWeight n) i)
      atTop (nhds (T.weight i)) := by
  have hsmall : Tendsto (fun n : ℕ =>
      |(T.roundedCount n i : ℝ) / n - T.weight i|) atTop (nhds 0) := by
    apply squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _)
      (g := fun n : ℕ => (T.classCount + 1 : ℝ) / n) ?_
      (tendsto_const_div_atTop_nhds_zero_nat _)
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have he : (T.roundedCount n i : ℝ) / n - T.weight i =
        ((T.roundedCount n i : ℝ) - T.weight i * n) / n := by field_simp
    rw [he, abs_div, abs_of_pos hnpos]
    exact div_le_div_of_nonneg_right (T.roundedCount_error n i) hnpos.le
  have hdiff : Tendsto (fun n : ℕ => (T.roundedCount n i : ℝ) / n - T.weight i)
      atTop (nhds 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    simpa only [Real.norm_eq_abs] using hsmall
  simpa only [canonicalLabel_proportions, sub_add_cancel, zero_add] using hdiff.add_const (T.weight i)

theorem tendsto_finiteHomDensity_realization (T : FiniteWeightedTemplate k) (A : FiniteGraph k) :
    Tendsto (fun n => finiteHomDensity A (T.realization n)) atTop
      (nhds ((T.profile A : Set.Icc (0 : ℝ) 1) : ℝ)) :=
  T.tendsto_finiteHomDensity_realize tendsto_id T.canonicalLabel T.tendsto_canonicalLabel_proportions A

end FiniteWeightedTemplate
end SingletonTransfer.Structure
