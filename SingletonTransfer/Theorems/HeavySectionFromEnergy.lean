module

public import SingletonTransfer.Weighted.FirstLevelEnergy
public import SingletonTransfer.Weighted.HypergraphSectionEnergyNumeric
public import Mathlib.Data.Finset.Max

/-! # A genuine heavy coordinate section from the original first-level energy -/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]

theorem exists_heavy_section_of_firstEnergy {μ : ∀ i, X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) (hρ : 0 < ρ)
    (U : Finset (∀ i, X i))
    (hlarge : 1024 * ρ ^ 2 ≤ mass (piWeight μ) U)
    (henergy : (mass (piWeight μ) U) ^ 2 ≤ 8 * ρ * firstEnergy μ (indicator U)) :
    ∃ (i : ι) (a : X i), (1 / 64 : ℝ) * (mass (piWeight μ) U / ρ) ^ (3 / 2 : ℝ) ≤
      coordinateMean μ (indicator U) i a := by
  classical
  let s := mass (piWeight μ) U
  let W := normSq (piWeight μ) (firstLevelSum μ (indicator U))
  have hπ := isProbabilityWeight_pi hμ
  have hs : 0 < s := lt_of_lt_of_le (by positivity) hlarge
  have hU : U.Nonempty := by
    by_contra hn
    have hz : s = 0 := by
      change mass (piWeight μ) U = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp [mass]
    exact (ne_of_gt hs) hz
  obtain ⟨x, hx⟩ := hU
  have hι : Nonempty ι := by
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      have hz : firstEnergy μ (indicator U) = 0 := by simp [firstEnergy]
      rw [hz, mul_zero] at henergy
      have hs2 := sq_pos_of_pos hs
      exact False.elim (not_le_of_gt hs2 henergy)
    | inr hnonempty => exact hnonempty
  obtain ⟨i₀⟩ := hι
  let sectionValue : (Σ i, X i) → ℝ := fun p => coordinateMean μ (indicator U) p.1 p.2
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ sectionValue
    (show (Finset.univ : Finset (Σ i, X i)).Nonempty from
      ⟨⟨i₀, x i₀⟩, Finset.mem_univ _⟩)
  let M := sectionValue p
  have hsections (i : ι) (a : X i) : coordinateMean μ (indicator U) i a ≤ M :=
    hp ⟨i, a⟩ (Finset.mem_univ _)
  have hf (y : ∀ i, X i) : 0 ≤ indicator U y := by
    by_cases hy : y ∈ U <;> simp [indicator, hy]
  have hM : 0 ≤ M := coordinateMean_nonneg (fun i => (hμ i).1) hf p.1 p.2
  have hmean : mean (piWeight μ) (indicator U) ≤ M := by
    rw [← mean_coordinateMean hμ (indicator U) i₀]
    calc
      mean (μ i₀) (coordinateMean μ (indicator U) i₀) ≤ mean (μ i₀) (fun _ => M) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hsections i₀ a) ((hμ i₀).1 a)
      _ = M := mean_const (hμ i₀) M
  have hbounded (i : ι) (a : X i) : |firstLevel μ (indicator U) i a| ≤ M :=
    firstLevel_abs_le hμ hf hmean hsections i a
  have hfourth : mean (piWeight μ) (fun y => (firstLevelSum μ (indicator U) y) ^ 4) ≤
      M ^ 2 * W + 3 * W ^ 2 := by
    have he : coordinateSum (firstLevel μ (indicator U)) = firstLevelSum μ (indicator U) := rfl
    have hh := fourthMoment_coordinateSum_le hμ (mean_firstLevel hμ (indicator U)) hbounded
    rw [he] at hh
    exact hh
  have hholder := indicator_holder_fourth hπ.1 U (firstLevelSum μ (indicator U))
  rw [inner_firstLevelSum hμ] at hholder
  have hmoment : W ^ 4 ≤ s ^ 3 * (M ^ 2 * W + 3 * W ^ 2) :=
    hholder.trans (mul_le_mul_of_nonneg_left hfourth (pow_nonneg hs.le 3))
  rw [firstEnergy_eq_normSq hμ] at henergy
  have hW : 0 ≤ W := normSq_nonneg hπ.1 _
  exact ⟨p.1, p.2, heavySection_energy_numeric hρ hM hlarge henergy hW hmoment⟩

end SingletonTransfer.WeightedKernel
