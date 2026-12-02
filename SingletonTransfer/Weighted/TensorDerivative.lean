module

public import SingletonTransfer.Weighted.RectangularPiKernel
public import SingletonTransfer.Weighted.BoxMean

/-!
# Actual open-coordinate derivatives of a finite tensor channel

The output type records one coordinate left open and the channel outputs in
all other coordinates. A recursive disjoint sum gives each coordinate once.
The derivative is an actual linear map between finite function spaces.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.TensorDerivative

open scoped BigOperators
open WeightedKernel

universe u v

def Space (X : Type u) (Y : Type v) : ℕ → Type (max u v)
  | 0 => PEmpty
  | t + 1 => (X × (Fin t → Y)) ⊕ (Y × Space X Y t)

instance spaceFintype {X : Type u} {Y : Type v} [Fintype X] [Fintype Y] (t : ℕ) :
    Fintype (Space X Y t) := by
  induction t with
  | zero => exact inferInstanceAs (Fintype PEmpty)
  | succ t ih =>
    let : Fintype (Space X Y t) := ih
    exact inferInstanceAs (Fintype ((X × (Fin t → Y)) ⊕ (Y × Space X Y t)))

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def weight (μ : X → ℝ) (ν : Y → ℝ) : (t : ℕ) → Space X Y t → ℝ
  | 0, d => nomatch d
  | t + 1, Sum.inl p => μ p.1 * piWeight (fun _ : Fin t => ν) p.2
  | t + 1, Sum.inr p => ν p.1 * weight μ ν t p.2

def derivative (μ : X → ℝ) (K : Y → X → ℝ) :
    {t : ℕ} → ((Fin t → X) → ℝ) → Space X Y t → ℝ
  | 0, _, d => nomatch d
  | t + 1, f, Sum.inl p =>
      WeightedChannel.apply (piWeight (fun _ : Fin t => μ))
        (WeightedChannel.piKernel (fun _ : Fin t => K))
        (fun z => f (Fin.cons p.1 z) - mean μ (fun x => f (Fin.cons x z))) p.2
  | _ + 1, f, Sum.inr p =>
      derivative μ K (fun z => WeightedChannel.apply μ K (fun x => f (Fin.cons x z)) p.1) p.2

def energy (μ : X → ℝ) (ν : Y → ℝ) (K : Y → X → ℝ)
    {t : ℕ} (f : (Fin t → X) → ℝ) : ℝ :=
  normSq (weight μ ν t) (derivative μ K f)

omit [Fintype X] [Fintype Y] in
theorem weight_nonneg {μ : X → ℝ} {ν : Y → ℝ}
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y) :
    ∀ t (d : Space X Y t), 0 ≤ weight μ ν t d := by
  intro t
  induction t with
  | zero => intro d; exact PEmpty.elim d
  | succ t ih =>
    intro d
    cases d with
    | inl p => exact mul_nonneg (hμ p.1) (piWeight_nonneg (fun _ => hν) p.2)
    | inr p => exact mul_nonneg (hν p.1) (ih p.2)

omit [Fintype Y] in
theorem derivative_add (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ}
    (f g : (Fin t → X) → ℝ) :
    derivative μ K (fun z => f z + g z) = fun d => derivative μ K f d + derivative μ K g d := by
  induction t with
  | zero => funext d; exact PEmpty.elim d
  | succ t ih =>
    funext d
    cases d with
    | inl p =>
      dsimp only [derivative]
      have he : (fun z : Fin t → X => (f (Fin.cons p.1 z) + g (Fin.cons p.1 z)) -
          mean μ (fun x => f (Fin.cons x z) + g (Fin.cons x z))) =
          fun z => (f (Fin.cons p.1 z) - mean μ (fun x => f (Fin.cons x z))) +
            (g (Fin.cons p.1 z) - mean μ (fun x => g (Fin.cons x z))) := by
        funext z
        rw [mean_add]
        ring
      rw [he, WeightedChannel.apply_add]
    | inr p =>
      dsimp only [derivative]
      simp_rw [WeightedChannel.apply_add]
      exact congrFun (ih _ _) p.2

omit [Fintype Y] in
theorem channel_apply_const_mul (μ : X → ℝ) (K : Y → X → ℝ)
    (c : ℝ) (f : X → ℝ) (y : Y) :
    WeightedChannel.apply μ K (fun x => c * f x) y = c * WeightedChannel.apply μ K f y := by
  simp only [WeightedChannel.apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

omit [Fintype Y] in
theorem derivative_const_mul (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ}
    (c : ℝ) (f : (Fin t → X) → ℝ) :
    derivative μ K (fun z => c * f z) = fun d => c * derivative μ K f d := by
  induction t with
  | zero => funext d; exact PEmpty.elim d
  | succ t ih =>
    funext d
    cases d with
    | inl p =>
      dsimp only [derivative]
      simp_rw [mean_const_mul, ← mul_sub]
      exact channel_apply_const_mul _ _ c _ _
    | inr p =>
      dsimp only [derivative]
      simp_rw [channel_apply_const_mul]
      exact congrFun (ih _) p.2

def linearMap (μ : X → ℝ) (K : Y → X → ℝ) (t : ℕ) :
    ((Fin t → X) → ℝ) →ₗ[ℝ] (Space X Y t → ℝ) where
  toFun := derivative μ K
  map_add' f g := derivative_add μ K f g
  map_smul' c f := derivative_const_mul μ K c f

omit [Fintype Y] in
theorem derivative_zero (μ : X → ℝ) (K : Y → X → ℝ) (t : ℕ) :
    derivative μ K (fun _ : Fin t → X => 0) = fun _ => 0 := (linearMap μ K t).map_zero

omit [Fintype Y] in
theorem derivative_mean {A : Type*} [Fintype A] (μ : X → ℝ) (K : Y → X → ℝ)
    {t : ℕ} (ω : A → ℝ) (f : A → (Fin t → X) → ℝ) (d : Space X Y t) :
    derivative μ K (fun z => mean ω (fun a => f a z)) d =
      mean ω (fun a => derivative μ K (f a) d) := by
  have he : (fun z => mean ω (fun a => f a z)) = ∑ a, ω a • f a := by
    funext z
    simp only [mean, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  change linearMap μ K t _ d = _
  rw [he, map_sum]
  simp only [map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mean, linearMap,
    LinearMap.coe_mk, AddHom.coe_mk]

omit [Fintype Y] in
theorem derivative_external_apply {A B : Type*} [Fintype A]
    (μ : X → ℝ) (K : Y → X → ℝ) {t : ℕ}
    (ω : A → ℝ) (L : B → A → ℝ) (f : A → (Fin t → X) → ℝ)
    (b : B) (d : Space X Y t) :
    derivative μ K (fun z => WeightedChannel.apply ω L (fun a => f a z) b) d =
      WeightedChannel.apply ω L (fun a => derivative μ K (f a) d) b :=
  derivative_mean μ K (fun a => ω a * L b a) f d

theorem derivative_const {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hK : WeightedChannel.Stationary μ ν K)
    (t : ℕ) (c : ℝ) : derivative μ K (fun _ : Fin t → X => c) = fun _ => 0 := by
  induction t with
  | zero => funext d; exact PEmpty.elim d
  | succ t ih =>
    funext d
    cases d with
    | inl p =>
      simp only [derivative, mean_const hμ, sub_self, WeightedChannel.apply, mul_zero,
        Finset.sum_const_zero]
    | inr p =>
      dsimp only [derivative]
      simp only [hK.apply_const]
      exact congrFun ih p.2

theorem energy_add_const {μ : X → ℝ} {ν : Y → ℝ} {K : Y → X → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hK : WeightedChannel.Stationary μ ν K)
    {t : ℕ} (f : (Fin t → X) → ℝ) (c : ℝ) :
    energy μ ν K (fun z => f z + c) = energy μ ν K f := by
  unfold energy
  rw [derivative_add, derivative_const hμ hK]
  simp only [add_zero]

end SingletonTransfer.TensorDerivative
