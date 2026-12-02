module

public import SingletonTransfer.Weighted.RectangularKernel

/-! # Tensor contraction for finite channels with different input and output types -/

@[expose] public section

namespace SingletonTransfer.WeightedChannel

open scoped BigOperators
open WeightedKernel

universe u v w z

variable {X : Type u} {Y : Type v} {A : Type w} {B : Type z}
  [Fintype X] [Fintype Y] [Fintype A] [Fintype B]

def prodKernel (K : A → X → ℝ) (L : B → Y → ℝ) (a : A × B) (x : X × Y) : ℝ :=
  K a.1 x.1 * L a.2 x.2

omit [Fintype A] [Fintype B] in
theorem rowMass_prod (μ : X → ℝ) (ν : Y → ℝ)
    (K : A → X → ℝ) (L : B → Y → ℝ) (a : A × B) :
    rowMass (prodWeight μ ν) (prodKernel K L) a = rowMass μ K a.1 * rowMass ν L a.2 := by
  simp only [rowMass, prodWeight, prodKernel, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro y _
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype X] [Fintype Y] in
theorem columnMass_prod (α : A → ℝ) (β : B → ℝ)
    (K : A → X → ℝ) (L : B → Y → ℝ) (x : X × Y) :
    columnMass (prodWeight α β) (prodKernel K L) x =
      columnMass α K x.1 * columnMass β L x.2 := by
  simp only [columnMass, prodWeight, prodKernel, Fintype.sum_prod_type, Finset.sum_mul,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro a _
  ring

theorem Stationary.prod {μ : X → ℝ} {ν : Y → ℝ} {α : A → ℝ} {β : B → ℝ}
    {K : A → X → ℝ} {L : B → Y → ℝ}
    (hK : Stationary μ α K) (hL : Stationary ν β L) :
    Stationary (prodWeight μ ν) (prodWeight α β) (prodKernel K L) := by
  constructor
  · intro a
    simp only [rowMass_prod, hK.1, hL.1, one_mul]
  · intro x
    simp only [columnMass_prod, hK.2, hL.2, one_mul]

omit [Fintype A] [Fintype B] in
theorem apply_prod (μ : X → ℝ) (ν : Y → ℝ)
    (K : A → X → ℝ) (L : B → Y → ℝ) (f : X × Y → ℝ) (a : A × B) :
    apply (prodWeight μ ν) (prodKernel K L) f a =
      apply μ K (fun x => apply ν L (fun y => f (x, y)) a.2) a.1 := by
  simp only [apply, prodWeight, prodKernel, Fintype.sum_prod_type, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  ring

/-- A common centered L² bound is preserved under the actual binary tensor
product, even when each factor changes its probability space. -/
theorem meanZeroBound_prod {μ : X → ℝ} {ν : Y → ℝ} {α : A → ℝ} {β : B → ℝ}
    {K : A → X → ℝ} {L : B → Y → ℝ} {ρ : ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (hα : Palette.IsProbabilityWeight α) (hβ : Palette.IsProbabilityWeight β)
    (hK : Stationary μ α K) (hL : Stationary ν β L)
    (hKpos : ∀ a x, 0 ≤ K a x)
    (hρK : MeanZeroBound μ α K ρ) (hρL : MeanZeroBound ν β L ρ) :
    MeanZeroBound (prodWeight μ ν) (prodWeight α β) (prodKernel K L) ρ := by
  intro f hf
  let h : X → ℝ := fun x => mean ν (fun y => f (x, y))
  let g : X × Y → ℝ := fun p => f p - h p.1
  have hsplit : f = fun p => h p.1 + g p := by funext p; dsimp [g]; ring
  have hg (x : X) : mean ν (fun y => g (x, y)) = 0 := by
    change mean ν (fun y => f (x, y) - h x) = 0
    rw [mean_sub_const_eq hν]
    exact sub_self _
  have hh : mean μ h = 0 := by simpa only [mean_prod] using hf
  let H : X × B → ℝ := fun p => apply ν L (fun y => g (p.1, y)) p.2
  let Q : A × B → ℝ := fun p => apply μ K (fun x => H (x, p.2)) p.1
  have hH (x : X) : mean β (fun b => H (x, b)) = 0 :=
    (hL.mean_apply _).trans (hg x)
  have hQ (a : A) : mean β (fun b => Q (a, b)) = 0 := by
    change mean β (fun b => apply μ K (fun x => H (x, b)) a) = 0
    rw [mean_apply_left]
    simp only [hH, apply, mul_zero, Finset.sum_const_zero]
  have hQbound : normSq (prodWeight α β) Q ≤
      ρ ^ 2 * normSq (prodWeight μ ν) g := by
    calc
      normSq (prodWeight α β) Q ≤ normSq (prodWeight μ β) H := by
        rw [normSq_prod_swap, normSq_prod_swap]
        apply Finset.sum_le_sum
        intro b _
        exact mul_le_mul_of_nonneg_left
          (hK.normSq_apply_le hμ.1 hα.1 hKpos (fun x => H (x, b))) (hβ.1 b)
      _ ≤ ρ ^ 2 * normSq (prodWeight μ ν) g := by
        rw [normSq_prod, normSq_prod, Finset.mul_sum]
        apply Finset.sum_le_sum
        intro x _
        have hc := mul_le_mul_of_nonneg_left (hρL (fun y => g (x, y)) (hg x)) (hμ.1 x)
        simpa only [mul_left_comm] using hc
  have hop : apply (prodWeight μ ν) (prodKernel K L) f =
      fun p => apply μ K h p.1 + Q p := by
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
    normSq (prodWeight α β) (apply (prodWeight μ ν) (prodKernel K L) f) =
        normSq α (apply μ K h) + normSq (prodWeight α β) Q := by
      rw [hop]
      exact normSq_prod_decomposition α hβ _ Q hQ
    _ ≤ ρ ^ 2 * normSq μ h + ρ ^ 2 * normSq (prodWeight μ ν) g :=
      add_le_add (hρK h hh) hQbound
    _ = ρ ^ 2 * normSq (prodWeight μ ν) f := by rw [hnorm]; ring

omit [Fintype Y] [Fintype B] in
theorem apply_comap (e : X ≃ A) (e' : Y ≃ B) (μ : A → ℝ) (K : B → A → ℝ)
    (f : X → ℝ) (y : Y) :
    apply (fun x => μ (e x)) (fun y x => K (e' y) (e x)) f y =
      apply μ K (fun a => f (e.symm a)) (e' y) := by
  apply Fintype.sum_equiv e
  intro x
  simp

theorem MeanZeroBound.comap {μ : A → ℝ} {ν : B → ℝ} {K : B → A → ℝ} {ρ : ℝ}
    (hK : MeanZeroBound μ ν K ρ) (e : X ≃ A) (e' : Y ≃ B) :
    MeanZeroBound (fun x => μ (e x)) (fun y => ν (e' y))
      (fun y x => K (e' y) (e x)) ρ := by
  intro f hf
  rw [mean_equiv e] at hf
  have h := hK (fun a => f (e.symm a)) hf
  rw [normSq_equiv e', normSq_equiv e]
  simpa only [apply_comap, Equiv.apply_symm_apply] using h

end SingletonTransfer.WeightedChannel
