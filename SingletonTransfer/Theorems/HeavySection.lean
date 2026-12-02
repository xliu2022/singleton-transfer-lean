module

public import SingletonTransfer.Weighted.SpectralLowerBound
public import SingletonTransfer.Weighted.IndependentMoments
public import SingletonTransfer.Weighted.HeavySectionNumeric
public import Mathlib.Data.Finset.Max

/-!
# A heavy coordinate section of an independent set

All quantities in the theorem are computed from the actual finite product
weights and kernels. A maximum coordinate section supplies the uniform
bound on the centered coordinate functions; the proved spectral and
fourth-moment estimates then force this maximum to be large.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]

/-- A positive-density independent set has a coordinate section of measure
at least one quarter of `(α / ρ)^(3/2)`. The density hypothesis itself forces
the index type to be nonempty, so this is not an additional assumption. -/
theorem exists_heavy_coordinate_section {μ : ∀ i, X i → ℝ}
    {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) (hρpos : 0 < ρ)
    (F : Finset (∀ i, X i))
    (hind : ∀ x ∈ F, ∀ y ∈ F, piKernel K x y = 0)
    (hlarge : 24 * ρ ^ 2 ≤ mass (piWeight μ) F) :
    ∃ (i : ι) (a : X i), (1 / 4 : ℝ) * (mass (piWeight μ) F / ρ) ^ (3 / 2 : ℝ) ≤
      coordinateMean μ (indicator F) i a := by
  classical
  let α := mass (piWeight μ) F
  let W := normSq (piWeight μ) (firstLevelSum μ (indicator F))
  have hw := isProbabilityWeight_pi hμ
  have hαpos : 0 < α := by
    have hs := sq_pos_of_pos hρpos
    change 24 * ρ ^ 2 ≤ α at hlarge
    nlinarith only [hs, hlarge]
  have hF : F.Nonempty := by
    by_contra hn
    have hzero : α = 0 := by
      change mass (piWeight μ) F = 0
      rw [Finset.not_nonempty_iff_eq_empty.mp hn]
      simp [mass]
    exact (ne_of_gt hαpos) hzero
  obtain ⟨x, hx⟩ := hF
  have hι : Nonempty ι := by
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      have hc := hind x hx x hx
      simp [piKernel] at hc
    | inr hnonempty => exact hnonempty
  obtain ⟨i₀⟩ := hι
  let sectionValue : (Σ i, X i) → ℝ := fun p => coordinateMean μ (indicator F) p.1 p.2
  obtain ⟨p, _, hp⟩ := Finset.exists_max_image Finset.univ sectionValue
    (show (Finset.univ : Finset (Σ i, X i)).Nonempty from
      ⟨⟨i₀, x i₀⟩, Finset.mem_univ _⟩)
  let M := sectionValue p
  have hsections (i : ι) (a : X i) : coordinateMean μ (indicator F) i a ≤ M :=
    hp ⟨i, a⟩ (Finset.mem_univ _)
  have hf (y : ∀ i, X i) : 0 ≤ indicator F y := by
    by_cases hy : y ∈ F <;> simp [indicator, hy]
  have hM : 0 ≤ M := coordinateMean_nonneg (fun i => (hμ i).1) hf p.1 p.2
  have hmean : mean (piWeight μ) (indicator F) ≤ M := by
    rw [← mean_coordinateMean hμ (indicator F) i₀]
    calc
      mean (μ i₀) (coordinateMean μ (indicator F) i₀) ≤ mean (μ i₀) (fun _ => M) :=
        Finset.sum_le_sum fun a _ =>
          mul_le_mul_of_nonneg_left (hsections i₀ a) ((hμ i₀).1 a)
      _ = M := mean_const (hμ i₀) M
  have hbounded (i : ι) (a : X i) : |firstLevel μ (indicator F) i a| ≤ M :=
    firstLevel_abs_le hμ hf hmean hsections i a
  have hfourth : mean (piWeight μ) (fun y => (firstLevelSum μ (indicator F) y) ^ 4) ≤
      M ^ 2 * W + 3 * W ^ 2 := by
    have he : coordinateSum (firstLevel μ (indicator F)) = firstLevelSum μ (indicator F) := rfl
    have hh := fourthMoment_coordinateSum_le hμ (mean_firstLevel hμ (indicator F)) hbounded
    rw [he] at hh
    exact hh
  have hholder := indicator_holder_fourth hw.1 F (firstLevelSum μ (indicator F))
  rw [inner_firstLevelSum hμ] at hholder
  have hmoment : W ^ 4 ≤ α ^ 3 * (M ^ 2 * W + 3 * W ^ 2) :=
    hholder.trans (mul_le_mul_of_nonneg_left hfourth (pow_nonneg hαpos.le 3))
  have hspectral := independent_spectral_lower_bound hμ hK hKpos hρ hρpos.le F hind
  have hW : 0 ≤ W := normSq_nonneg hw.1 _
  have hbound := heavySection_numeric hρpos hM hlarge hspectral hW hmoment
  exact ⟨p.1, p.2, hbound⟩

end SingletonTransfer.WeightedKernel
