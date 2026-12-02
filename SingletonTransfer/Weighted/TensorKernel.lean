module

public import SingletonTransfer.Weighted.Kernel
public import Mathlib.Data.Fintype.BigOperators

/-!
# Products of finite weighted kernels

The product operator is an actual double finite sum. Splitting a function into
its row mean and a row-centered remainder gives an orthogonal squared-norm
decomposition. One factor uses its mean-zero bound, while the other uses its
full stochastic contraction. The common bound therefore survives products.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators

universe u v
variable {X : Type u} {Y : Type v}
variable [Fintype X] [Fintype Y]

def prodWeight (μ : X → ℝ) (ν : Y → ℝ) (p : X × Y) : ℝ := μ p.1 * ν p.2

def prodKernel (K : X → X → ℝ) (L : Y → Y → ℝ) (p q : X × Y) : ℝ :=
  K p.1 q.1 * L p.2 q.2

theorem isProbabilityWeight_prod {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν) :
    Palette.IsProbabilityWeight (prodWeight μ ν) := by
  constructor
  · intro p
    exact mul_nonneg (hμ.1 p.1) (hν.1 p.2)
  · simp [prodWeight, Fintype.sum_prod_type, ← Finset.mul_sum, hμ.2, hν.2]

omit [Fintype X] [Fintype Y] in
theorem prodKernel_nonneg {K : X → X → ℝ} {L : Y → Y → ℝ}
    (hK : ∀ x y, 0 ≤ K x y) (hL : ∀ x y, 0 ≤ L x y) (p q : X × Y) :
    0 ≤ prodKernel K L p q := mul_nonneg (hK _ _) (hL _ _)

theorem rowMass_prod (μ : X → ℝ) (ν : Y → ℝ)
    (K : X → X → ℝ) (L : Y → Y → ℝ) (p : X × Y) :
    rowMass (prodWeight μ ν) (prodKernel K L) p = rowMass μ K p.1 * rowMass ν L p.2 := by
  simp only [rowMass, prodWeight, prodKernel, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem columnMass_prod (μ : X → ℝ) (ν : Y → ℝ)
    (K : X → X → ℝ) (L : Y → Y → ℝ) (p : X × Y) :
    columnMass (prodWeight μ ν) (prodKernel K L) p =
      columnMass μ K p.1 * columnMass ν L p.2 := by
  simp only [columnMass, prodWeight, prodKernel, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem DoublyStochastic.prod {μ : X → ℝ} {ν : Y → ℝ}
    {K : X → X → ℝ} {L : Y → Y → ℝ}
    (hK : DoublyStochastic μ K) (hL : DoublyStochastic ν L) :
    DoublyStochastic (prodWeight μ ν) (prodKernel K L) := by
  constructor
  · intro p
    simp [rowMass_prod, hK.1, hL.1]
  · intro p
    simp [columnMass_prod, hK.2, hL.2]

theorem mean_prod (μ : X → ℝ) (ν : Y → ℝ) (f : X × Y → ℝ) :
    mean (prodWeight μ ν) f = mean μ (fun x => mean ν (fun y => f (x, y))) := by
  simp only [mean, prodWeight, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem normSq_prod (μ : X → ℝ) (ν : Y → ℝ) (f : X × Y → ℝ) :
    normSq (prodWeight μ ν) f = ∑ x, μ x * normSq ν (fun y => f (x, y)) := by
  simp only [normSq, prodWeight, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

theorem normSq_prod_swap (μ : X → ℝ) (ν : Y → ℝ) (f : X × Y → ℝ) :
    normSq (prodWeight μ ν) f = ∑ y, ν y * normSq μ (fun x => f (x, y)) := by
  rw [normSq_prod]
  simp only [normSq, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

theorem apply_prod (μ : X → ℝ) (ν : Y → ℝ)
    (K : X → X → ℝ) (L : Y → Y → ℝ) (f : X × Y → ℝ) (p : X × Y) :
    apply (prodWeight μ ν) (prodKernel K L) f p =
      apply μ K (fun x => apply ν L (fun y => f (x, y)) p.2) p.1 := by
  simp only [apply, prodWeight, prodKernel, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

theorem apply_add (μ : X → ℝ) (K : X → X → ℝ) (f g : X → ℝ) (x : X) :
    apply μ K (fun y => f y + g y) x = apply μ K f x + apply μ K g x := by
  simp only [apply, mul_add, Finset.sum_add_distrib]

theorem DoublyStochastic.apply_const {μ : X → ℝ} {K : X → X → ℝ}
    (hK : DoublyStochastic μ K) (b : ℝ) (x : X) : apply μ K (fun _ => b) x = b := by
  simp only [apply, ← Finset.sum_mul]
  change rowMass μ K x * b = b
  rw [hK.1, one_mul]

theorem mean_sub_const_eq {μ : X → ℝ} (hμ : Palette.IsProbabilityWeight μ)
    (f : X → ℝ) (b : ℝ) : mean μ (fun x => f x - b) = mean μ f - b := by
  simp only [mean, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hμ.2, one_mul]

theorem mean_apply_left (μ : X → ℝ) (ν : Y → ℝ) (K : X → X → ℝ)
    (f : X × Y → ℝ) (x : X) :
    mean ν (fun y => apply μ K (fun z => f (z, y)) x) =
      apply μ K (fun z => mean ν (fun y => f (z, y))) x := by
  simp only [mean, apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- Orthogonality of a row-constant function and a row-centered function. -/
theorem normSq_prod_decomposition (μ : X → ℝ) {ν : Y → ℝ}
    (hν : Palette.IsProbabilityWeight ν) (h : X → ℝ) (g : X × Y → ℝ)
    (hg : ∀ x, mean ν (fun y => g (x, y)) = 0) :
    normSq (prodWeight μ ν) (fun p => h p.1 + g p) =
      normSq μ h + normSq (prodWeight μ ν) g := by
  have hrow (x : X) : normSq ν (fun y => h x + g (x, y)) =
      (h x) ^ 2 + normSq ν (fun y => g (x, y)) := by
    have he (y : Y) : ν y * (h x + g (x, y)) ^ 2 =
        (h x) ^ 2 * ν y + (2 * h x) * (ν y * g (x, y)) + ν y * (g (x, y)) ^ 2 := by ring
    simp only [normSq, he, Finset.sum_add_distrib, ← Finset.mul_sum]
    change (h x) ^ 2 * (∑ y, ν y) + (2 * h x) * mean ν (fun y => g (x, y)) + _ = _
    rw [hν.2, hg x]
    ring
  rw [normSq_prod, normSq_prod]
  simp_rw [hrow]
  simp only [mul_add, Finset.sum_add_distrib]
  rfl

/-- The same mean-zero bound survives the binary tensor product. Only the
first factor's full stochastic contraction is needed in addition to the two
mean-zero estimates, so no restriction on the numerical value of ρ is needed. -/
theorem meanZeroBound_prod {μ : X → ℝ} {ν : Y → ℝ}
    {K : X → X → ℝ} {L : Y → Y → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hK : DoublyStochastic μ K) (hL : DoublyStochastic ν L)
    (hKpos : ∀ x y, 0 ≤ K x y)
    (hρK : MeanZeroBound μ K ρ) (hρL : MeanZeroBound ν L ρ) :
    MeanZeroBound (prodWeight μ ν) (prodKernel K L) ρ := by
  intro f hf
  let h : X → ℝ := fun x => mean ν (fun y => f (x, y))
  let g : X × Y → ℝ := fun p => f p - h p.1
  have hsplit : f = fun p => h p.1 + g p := by funext p; dsimp [g]; ring
  have hg (x : X) : mean ν (fun y => g (x, y)) = 0 := by
    change mean ν (fun y => f (x, y) - h x) = 0
    rw [mean_sub_const_eq hν]
    exact sub_self _
  have hh : mean μ h = 0 := by
    simpa only [mean_prod] using hf
  let H : X × Y → ℝ := fun p => apply ν L (fun y => g (p.1, y)) p.2
  let B : X × Y → ℝ := fun p => apply μ K (fun x => H (x, p.2)) p.1
  have hH (x : X) : mean ν (fun y => H (x, y)) = 0 :=
    (hL.mean_apply _).trans (hg x)
  have hB (x : X) : mean ν (fun y => B (x, y)) = 0 := by
    change mean ν (fun y => apply μ K (fun z => H (z, y)) x) = 0
    rw [mean_apply_left]
    simp only [hH, apply, mul_zero, Finset.sum_const_zero]
  have hBbound : normSq (prodWeight μ ν) B ≤ ρ ^ 2 * normSq (prodWeight μ ν) g := by
    calc
      normSq (prodWeight μ ν) B ≤ normSq (prodWeight μ ν) H := by
        rw [normSq_prod_swap, normSq_prod_swap]
        apply Finset.sum_le_sum
        intro y _
        exact mul_le_mul_of_nonneg_left (hK.normSq_apply_le hμ.1 hKpos (fun x => H (x, y))) (hν.1 y)
      _ ≤ ρ ^ 2 * normSq (prodWeight μ ν) g := by
        rw [normSq_prod, normSq_prod, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        have hc := mul_le_mul_of_nonneg_left (hρL (fun y => g (x, y)) (hg x)) (hμ.1 x)
        simpa only [mul_left_comm] using hc
  have hop : apply (prodWeight μ ν) (prodKernel K L) f =
      fun p => apply μ K h p.1 + B p := by
    funext p
    rw [apply_prod]
    have he (x : X) : apply ν L (fun y => f (x, y)) p.2 = h x + H (x, p.2) := by
      have hfx : (fun y => f (x, y)) = fun y => h x + g (x, y) := by
        funext y; dsimp [g]; ring
      rw [hfx, apply_add, hL.apply_const]
    simp only [he, apply_add]
    rfl
  have hnorm : normSq (prodWeight μ ν) f = normSq μ h + normSq (prodWeight μ ν) g := by
    conv_lhs => rw [hsplit]
    exact normSq_prod_decomposition μ hν h g hg
  calc
    normSq (prodWeight μ ν) (apply (prodWeight μ ν) (prodKernel K L) f) =
        normSq μ (apply μ K h) + normSq (prodWeight μ ν) B := by
      rw [hop]
      exact normSq_prod_decomposition μ hν _ B hB
    _ ≤ ρ ^ 2 * normSq μ h + ρ ^ 2 * normSq (prodWeight μ ν) g :=
      add_le_add (hρK h hh) hBbound
    _ = ρ ^ 2 * normSq (prodWeight μ ν) f := by rw [hnorm]; ring

/-- Means are invariant under a bijective change of colors. -/
theorem mean_equiv (e : X ≃ Y) (ν : Y → ℝ) (f : X → ℝ) :
    mean (fun x => ν (e x)) f = mean ν (fun y => f (e.symm y)) := by
  apply Fintype.sum_equiv e
  intro x
  simp

theorem normSq_equiv (e : X ≃ Y) (ν : Y → ℝ) (f : X → ℝ) :
    normSq (fun x => ν (e x)) f = normSq ν (fun y => f (e.symm y)) := by
  apply Fintype.sum_equiv e
  intro x
  simp

theorem apply_equiv (e : X ≃ Y) (ν : Y → ℝ) (L : Y → Y → ℝ)
    (f : X → ℝ) (x : X) :
    apply (fun z => ν (e z)) (fun z t => L (e z) (e t)) f x =
      apply ν L (fun y => f (e.symm y)) (e x) := by
  apply Fintype.sum_equiv e
  intro z
  simp

/-- Transport a mean-zero bound along an actual equivalence of color types. -/
theorem MeanZeroBound.comap {ν : Y → ℝ} {L : Y → Y → ℝ} {ρ : ℝ}
    (hL : MeanZeroBound ν L ρ) (e : X ≃ Y) :
    MeanZeroBound (fun x => ν (e x)) (fun x y => L (e x) (e y)) ρ := by
  intro f hf
  rw [mean_equiv e] at hf
  have h := hL (fun y => f (e.symm y)) hf
  rw [normSq_equiv e, normSq_equiv e]
  simpa only [apply_equiv, Equiv.apply_symm_apply] using h

end SingletonTransfer.WeightedKernel
