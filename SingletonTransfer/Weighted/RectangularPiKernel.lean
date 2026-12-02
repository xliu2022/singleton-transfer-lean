module

public import SingletonTransfer.Weighted.RectangularTensorKernel

/-! # Dimension-free contraction for finite dependent products of channels -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v w

variable {ι : Type u} {X : ι → Type v} {Y : ι → Type w} [Fintype ι]

def piKernel (K : ∀ i, Y i → X i → ℝ) (y : ∀ i, Y i) (x : ∀ i, X i) : ℝ :=
  ∏ i, K i (y i) (x i)

theorem piKernel_nonneg {K : ∀ i, Y i → X i → ℝ}
    (hK : ∀ i y x, 0 ≤ K i y x) (y : ∀ i, Y i) (x : ∀ i, X i) :
    0 ≤ piKernel K y x := Finset.prod_nonneg fun i _ => hK i (y i) (x i)

variable [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]

omit [∀ i, Fintype (Y i)] in
theorem rowMass_pi (μ : ∀ i, X i → ℝ) (K : ∀ i, Y i → X i → ℝ) (y : ∀ i, Y i) :
    rowMass (piWeight μ) (piKernel K) y = ∏ i, rowMass (μ i) (K i) (y i) := by
  simp only [rowMass, piWeight, piKernel, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x * K i (y i) x)).symm

omit [∀ i, Fintype (X i)] in
theorem columnMass_pi (ν : ∀ i, Y i → ℝ) (K : ∀ i, Y i → X i → ℝ) (x : ∀ i, X i) :
    columnMass (piWeight ν) (piKernel K) x = ∏ i, columnMass (ν i) (K i) (x i) := by
  simp only [columnMass, piWeight, piKernel, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => ν i y * K i y (x i))).symm

theorem Stationary.pi {μ : ∀ i, X i → ℝ} {ν : ∀ i, Y i → ℝ}
    {K : ∀ i, Y i → X i → ℝ} (hK : ∀ i, Stationary (μ i) (ν i) (K i)) :
    Stationary (piWeight μ) (piWeight ν) (piKernel K) := by
  constructor
  · intro y
    rw [rowMass_pi]
    exact Finset.prod_eq_one fun i _ => (hK i).1 (y i)
  · intro x
    rw [columnMass_pi]
    exact Finset.prod_eq_one fun i _ => (hK i).2 (x i)

omit [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)] in
theorem piKernel_split (K : ∀ i, Y i → X i → ℝ) (i : ι) (y : ∀ i, Y i) (x : ∀ i, X i) :
    piKernel K y x = prodKernel (K i) (piKernel (fun j : { j // j ≠ i } => K j))
      (Equiv.piSplitAt i Y y) (Equiv.piSplitAt i X x) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

theorem meanZeroBound_pi {μ : ∀ i, X i → ℝ} {ν : ∀ i, Y i → ℝ}
    {K : ∀ i, Y i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (hK : ∀ i, Stationary (μ i) (ν i) (K i))
    (hKpos : ∀ i y x, 0 ≤ K i y x)
    (hρ : ∀ i, MeanZeroBound (μ i) (ν i) (K i) ρ) :
    MeanZeroBound (piWeight μ) (piWeight ν) (piKernel K) ρ := by
  classical
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      intro f hf
      have hone (y : ∀ i, Y i) (x : ∀ i, X i) : piKernel K y x = 1 := by simp [piKernel]
      have hop : apply (piWeight μ) (piKernel K) f = fun _ => 0 := by
        funext y
        simpa only [apply, hone, mul_one, mean] using hf
      rw [hop]
      have hnonneg := mul_nonneg (sq_nonneg ρ)
        (normSq_nonneg (isProbabilityWeight_pi hμ).1 f)
      simpa only [normSq, zero_pow (by decide : 2 ≠ 0), mul_zero,
        Finset.sum_const_zero] using hnonneg
    | inr hnonempty =>
      obtain ⟨i⟩ := hnonempty
      have hcard : Fintype.card { j : ι // j ≠ i } < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      have hrest := ih (Fintype.card { j : ι // j ≠ i }) hcard
        (ι := { j : ι // j ≠ i }) (X := fun j => X j) (Y := fun j => Y j)
        (μ := fun j => μ j) (ν := fun j => ν j) (K := fun j => K j)
        (fun j => hμ j) (fun j => hν j) (fun j => hK j)
        (fun j => hKpos j) (fun j => hρ j) rfl
      have hp := (meanZeroBound_prod (hμ i)
        (isProbabilityWeight_pi (fun j : { j // j ≠ i } => hμ j)) (hν i)
        (isProbabilityWeight_pi (fun j : { j // j ≠ i } => hν j))
        (hK i) (Stationary.pi (fun j : { j // j ≠ i } => hK j))
        (hKpos i) (hρ i) hrest).comap (Equiv.piSplitAt i X) (Equiv.piSplitAt i Y)
      simpa only [← piWeight_split, ← piKernel_split] using hp

end SingletonTransfer.WeightedChannel
