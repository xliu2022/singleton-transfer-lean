module

public import SingletonTransfer.Weighted.TensorKernel
public import Mathlib.Logic.Equiv.Prod

/-!
# Finite dependent products of weighted kernels

Weights and kernels are pointwise products over the actual coordinate types.
The mean-zero bound follows by splitting off one coordinate, applying the
binary product theorem, and transporting back along `Equiv.piSplitAt`.
Empty products are included: their kernel is constant one and annihilates
every mean-zero function.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {ι : Type u} {X : ι → Type v} [Fintype ι]

def piWeight (μ : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∏ i, μ i (x i)

def piKernel (K : ∀ i, X i → X i → ℝ) (x y : ∀ i, X i) : ℝ :=
  ∏ i, K i (x i) (y i)

theorem piWeight_nonneg {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i x, 0 ≤ μ i x) (x : ∀ i, X i) : 0 ≤ piWeight μ x :=
  Finset.prod_nonneg fun i _ => hμ i (x i)

theorem piKernel_nonneg {K : ∀ i, X i → X i → ℝ}
    (hK : ∀ i x y, 0 ≤ K i x y) (x y : ∀ i, X i) : 0 ≤ piKernel K x y :=
  Finset.prod_nonneg fun i _ => hK i (x i) (y i)

theorem piKernel_symmetric {K : ∀ i, X i → X i → ℝ}
    (hK : ∀ i x y, K i x y = K i y x) (x y : ∀ i, X i) :
    piKernel K x y = piKernel K y x :=
  Finset.prod_congr rfl fun i _ => hK i (x i) (y i)

theorem piKernel_supported {G : ∀ i, X i → X i → Prop}
    {K : ∀ i, X i → X i → ℝ} (hK : ∀ i, Supported (G i) (K i)) :
    Supported (fun x y => ∀ i, G i (x i) (y i)) (piKernel K) := by
  classical
  intro x y hxy
  obtain ⟨i, hi⟩ := not_forall.mp hxy
  exact Finset.prod_eq_zero (Finset.mem_univ i) (hK i (x i) (y i) hi)

variable [DecidableEq ι] [∀ i, Fintype (X i)]

theorem isProbabilityWeight_pi {μ : ∀ i, X i → ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i)) :
    Palette.IsProbabilityWeight (piWeight μ) := by
  constructor
  · exact piWeight_nonneg fun i => (hμ i).1
  · change (∑ x : ∀ i, X i, ∏ i, μ i (x i)) = 1
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun i _ => (hμ i).2

theorem rowMass_pi (μ : ∀ i, X i → ℝ) (K : ∀ i, X i → X i → ℝ)
    (x : ∀ i, X i) :
    rowMass (piWeight μ) (piKernel K) x = ∏ i, rowMass (μ i) (K i) (x i) := by
  simp only [rowMass, piWeight, piKernel, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i y => μ i y * K i (x i) y)).symm

theorem columnMass_pi (μ : ∀ i, X i → ℝ) (K : ∀ i, X i → X i → ℝ)
    (y : ∀ i, X i) :
    columnMass (piWeight μ) (piKernel K) y = ∏ i, columnMass (μ i) (K i) (y i) := by
  simp only [columnMass, piWeight, piKernel, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun i x => μ i x * K i x (y i))).symm

theorem DoublyStochastic.pi {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ}
    (hK : ∀ i, DoublyStochastic (μ i) (K i)) :
    DoublyStochastic (piWeight μ) (piKernel K) := by
  constructor
  · intro x
    rw [rowMass_pi]
    exact Finset.prod_eq_one fun i _ => (hK i).1 (x i)
  · intro y
    rw [columnMass_pi]
    exact Finset.prod_eq_one fun i _ => (hK i).2 (y i)

omit [∀ i, Fintype (X i)] in
theorem piWeight_split (μ : ∀ i, X i → ℝ) (i : ι) (x : ∀ i, X i) :
    piWeight μ x = prodWeight (μ i) (piWeight (fun j : { j // j ≠ i } => μ j))
      (Equiv.piSplitAt i X x) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

omit [∀ i, Fintype (X i)] in
theorem piKernel_split (K : ∀ i, X i → X i → ℝ) (i : ι) (x y : ∀ i, X i) :
    piKernel K x y = prodKernel (K i) (piKernel (fun j : { j // j ≠ i } => K j))
      (Equiv.piSplitAt i X x) (Equiv.piSplitAt i X y) :=
  Fintype.prod_eq_mul_prod_subtype_ne _ i

/-- A common mean-zero bound is preserved by every finite dependent product,
including the empty product. No restriction on the value of `ρ` is needed. -/
theorem meanZeroBound_pi {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hK : ∀ i, DoublyStochastic (μ i) (K i))
    (hKpos : ∀ i x y, 0 ≤ K i x y)
    (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ) :
    MeanZeroBound (piWeight μ) (piKernel K) ρ := by
  classical
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      intro f hf
      have hone (x y : ∀ i, X i) : piKernel K x y = 1 := by simp [piKernel]
      have hop : apply (piWeight μ) (piKernel K) f = fun _ => 0 := by
        funext x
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
        (ι := { j : ι // j ≠ i }) (X := fun j => X j)
        (μ := fun j => μ j) (K := fun j => K j)
        (fun j => hμ j) (fun j => hK j) (fun j => hKpos j) (fun j => hρ j) rfl
      have hprod := (meanZeroBound_prod (hμ i)
        (isProbabilityWeight_pi (fun j : { j // j ≠ i } => hμ j))
        (hK i) (DoublyStochastic.pi (fun j : { j // j ≠ i } => hK j))
        (hKpos i) (hρ i) hrest).comap (Equiv.piSplitAt i X)
      simpa only [← piWeight_split, ← piKernel_split] using hprod

end SingletonTransfer.WeightedKernel
