module

public import SingletonTransfer.Weighted.ChannelTargetEmbedding
public import SingletonTransfer.Weighted.ChannelCrossMass
public import SingletonTransfer.Weighted.RectangularPiKernel

/-! # Genuine supported rectangular couplings and their finite products -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedChannel

open WeightedKernel
open scoped BigOperators

universe u v w z

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]

def MixingCoupling (μ : X → ℝ) (ν : Y → ℝ) (R : X → Y → Prop) (ρ : ℝ) : Prop :=
  ∃ K : Y → X → ℝ, (∀ y x, 0 ≤ K y x) ∧ Stationary μ ν K ∧ MeanZeroBound μ ν K ρ ∧
    ∀ x y, μ x ≠ 0 → ν y ≠ 0 → K y x ≠ 0 → R x y

theorem MixingCoupling.constant {μ : X → ℝ} {ν : Y → ℝ} {R : X → Y → Prop}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν) (ρ : ℝ)
    (hR : ∀ x y, μ x ≠ 0 → ν y ≠ 0 → R x y) : MixingCoupling μ ν R ρ :=
  ⟨fun _ _ => 1, fun _ _ => zero_le_one, stationary_constant hμ hν,
    meanZeroBound_constant μ ν hμ.1 ρ, fun x y hx hy _ => hR x y hx hy⟩

omit [Fintype X] [Fintype Y] in
theorem exists_preimage_of_pushWeight_ne_zero {U : Type w} [Fintype U]
    (e : U → X) (μ : U → ℝ) (x : X) (hx : Palette.pushWeight e μ x ≠ 0) :
    ∃ u, e u = x := by
  classical
  by_contra h
  apply hx
  unfold Palette.pushWeight
  apply Finset.sum_eq_zero
  intro u hu
  exact (h ⟨u, (Finset.mem_filter.mp hu).2⟩).elim

theorem MixingCoupling.of_embeddings {U : Type w} {V : Type z} [Fintype U] [Fintype V]
    (e : U ↪ X) (e' : V ↪ Y) {μ : U → ℝ} {ν : V → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (K : V → U → ℝ) (hpos : ∀ v u, 0 ≤ K v u) (hstat : Stationary μ ν K)
    {ρ : ℝ} (hbound : MeanZeroBound μ ν K ρ) {R : X → Y → Prop}
    (hsupp : ∀ u v, K v u ≠ 0 → R (e u) (e' v)) :
    MixingCoupling (Palette.pushWeight e μ) (Palette.pushWeight e' ν) R ρ := by
  let L := targetEmbeddingKernel e' (sourceEmbeddingKernel e K)
  refine ⟨L, targetEmbeddingKernel_nonneg e' (sourceEmbeddingKernel_nonneg e hpos),
    (hstat.sourceEmbedding hν e).targetEmbedding (hμ.pushWeight e) e',
    (hbound.sourceEmbedding e).targetEmbedding e', ?_⟩
  intro x y hx hy hL
  obtain ⟨u, rfl⟩ := exists_preimage_of_pushWeight_ne_zero e μ x hx
  obtain ⟨v, rfl⟩ := exists_preimage_of_pushWeight_ne_zero e' ν y hy
  exact hsupp u v (by
    simpa only [L, targetEmbeddingKernel_apply, sourceEmbeddingKernel_apply] using hL)

theorem MixingCoupling.cross_mean_le_sq {μ : X → ℝ} {ν : Y → ℝ}
    {R : X → Y → Prop} {ρ : ℝ} (h : MixingCoupling μ ν R ρ)
    (hμ : Palette.IsProbabilityWeight μ) (hν : Palette.IsProbabilityWeight ν)
    (f : X → ℝ) (g : Y → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ y, 0 ≤ g y) (hg1 : ∀ y, g y ≤ 1)
    (hcross : ∀ x y, f x ≠ 0 → g y ≠ 0 → ¬ R x y) :
    mean μ f * mean ν g ≤ ρ ^ 2 := by
  obtain ⟨K, _, hs, hb, hR⟩ := h
  apply hb.cross_mean_le_sq hμ hν hs f g hf0 hf1 hg0 hg1
  unfold mean apply
  apply Finset.sum_eq_zero
  intro y _
  dsimp only
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_eq_zero
  intro x _
  by_cases hμx : μ x = 0
  · simp only [hμx, zero_mul, mul_zero]
  by_cases hνy : ν y = 0
  · simp only [hνy, zero_mul]
  by_cases hfx : f x = 0
  · simp only [hfx, mul_zero, zero_mul]
  by_cases hgy : g y = 0
  · simp only [hgy, mul_zero]
  by_cases hK : K y x = 0
  · simp only [hK, mul_zero, zero_mul]
  exact (hcross x y hfx hgy (hR x y hμx hνy hK)).elim

section Product

variable {I : Type w} {A : I → Type u} {B : I → Type v}
  [Fintype I] [DecidableEq I] [∀ i, Fintype (A i)] [∀ i, Fintype (B i)]

theorem MixingCoupling.pi {μ : ∀ i, A i → ℝ} {ν : ∀ i, B i → ℝ}
    {R : ∀ i, A i → B i → Prop} {ρ : ℝ}
    (hμ : ∀ i, Palette.IsProbabilityWeight (μ i))
    (hν : ∀ i, Palette.IsProbabilityWeight (ν i))
    (h : ∀ i, MixingCoupling (μ i) (ν i) (R i) ρ) :
    MixingCoupling (piWeight μ) (piWeight ν) (fun x y => ∀ i, R i (x i) (y i)) ρ := by
  classical
  choose K hpos hstat hbound hsupp using h
  refine ⟨piKernel K, piKernel_nonneg hpos, Stationary.pi hstat,
    meanZeroBound_pi hμ hν hstat hpos hbound, ?_⟩
  intro x y hx hy hK i
  exact hsupp i (x i) (y i)
    ((Finset.prod_ne_zero_iff.mp hx) i (Finset.mem_univ _))
    ((Finset.prod_ne_zero_iff.mp hy) i (Finset.mem_univ _))
    ((Finset.prod_ne_zero_iff.mp hK) i (Finset.mem_univ _))

end Product

end SingletonTransfer.WeightedChannel
