module

public import SingletonTransfer.Regularity.PolyadRegularity

/-!
# An additive loss budget for reduced extraction

The exact polyad count yields a rational density bound. The following
inequality puts its five errors on a common additive scale. When their sum
is at most `ε`, the actual selected reduced graph is `(d-ε)`-dense.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

namespace ReducedGraph

universe u

theorem UniformDense.mono {k : ℕ} {I : Type u} [LinearOrder I]
    {R : ReducedGraph k I} {d d' : ℝ} (hR : R.UniformDense d) (hdd : d' ≤ d) :
    R.UniformDense d' := by
  intro e
  exact (mul_le_mul_of_nonneg_right hdd
    (Finset.prod_nonneg fun i _ => Nat.cast_nonneg
      (R.size (KGraph.faceTuple e.val e.property i)))).trans (hR e)

end ReducedGraph

namespace Regularity

/-- The exact balanced-cell bound loses at most the sum of the five
nonnegative errors when the input density is at most one. -/
theorem sub_losses_le_balanced_density {d τ ξ η β γ : ℝ}
    (hd : d ≤ 1) (hτ : 0 ≤ τ) (hξ : 0 ≤ ξ) (hη : 0 ≤ η)
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) :
    d - (τ + ξ + γ + β + η) ≤
      ((d - τ) * (1 - ξ) - γ - β) / (1 + η) := by
  apply (le_div_iff₀ (by linarith : 0 < 1 + η)).mpr
  nlinarith [mul_nonneg hτ hξ, mul_nonneg hη (sub_nonneg.mpr hd),
    mul_nonneg hη hτ, mul_nonneg hη hξ,
    mul_nonneg hη hγ, mul_nonneg hη hβ, sq_nonneg η]

namespace FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  (P : FacePartition k I V)

/-- An explicit total loss budget gives the usual `d-ε` output, using
actual relative regularity and actual cell sizes throughout. -/
theorem regularReduced_uniformDense_of_loss_budget
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (test : ∀ e : Face k I, P.Profile e → Finset (LocalVertices V e.val) → Prop)
    (B err : Face k I → ℝ) {δ τ d ξ η β γ ε : ℝ}
    (hd : d ≤ 1) (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (hξ : 0 ≤ ξ)
    (hη : 0 ≤ η) (hβ : 0 ≤ β) (hγ : 0 ≤ γ)
    (hbudget : τ + ξ + γ + β + η ≤ ε)
    (hH : ∀ e, H e ⊆ Ω e) (hB : ∀ e, 0 < B e)
    (hupper : ∀ e (p : P.Profile e),
      ((P.cellEdges e (Ω e) p).card : ℝ) ≤ (1 + η) * B e)
    (hlower : ∀ e, (1 - ξ) * B e * (Fintype.card (P.Profile e) : ℝ) ≤
      ((Ω e).card : ℝ))
    (hdense : ∀ e, d * ((Ω e).card : ℝ) - err e ≤ ((H e).card : ℝ))
    (herr : ∀ e, err e ≤ γ * B e * (Fintype.card (P.Profile e) : ℝ))
    (hirreg : ∀ e, P.irregularMass e (Ω e)
      (P.PolyadRegular e (Ω e) (H e) (test e) δ) ≤
        β * B e * (Fintype.card (P.Profile e) : ℝ)) :
    (P.regularReduced Ω H test δ τ).UniformDense (d - ε) := by
  have h := P.regularReduced_uniformDense_of_balanced Ω H test B err
    hτ hdτ (by linarith : 0 < 1 + η) hH hB hupper hlower hdense herr hirreg
  apply h.mono
  exact (sub_le_sub_left hbudget d).trans
    (sub_losses_le_balanced_density hd hτ hξ hη hβ hγ)

end FacePartition
end Regularity
end SingletonTransfer
