module

public import SingletonTransfer.Palette.AverageCoordinateDegree
public import SingletonTransfer.Palette.RationalWeights
public import SingletonTransfer.Palette.ShadowSelectorParameters
public import SingletonTransfer.Palette.EmpiricalWeights

/-!
# Rational coordinate-degree certificates

Finite sums over a rational probability vector give executable degree
tests. Their casts agree exactly with the real weighted degrees.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

def rationalConditionalDegree (P : Palette k V) (w : V → ℚ)
    (s : Fin k) (x : V) : ℚ :=
  ∑ t ∈ P.tuples, if t s = x then ∏ i ∈ Finset.univ.erase s, w (t i) else 0

@[simp] theorem rationalConditionalDegree_cast (P : Palette k V) (w : V → ℚ)
    (s : Fin k) (x : V) :
    (rationalConditionalDegree P w s x : ℝ) =
      conditionalDegree P (fun y => (w y : ℝ)) s x := by
  simp only [rationalConditionalDegree, conditionalDegree, Rat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  split_ifs <;> simp only [Rat.cast_prod, Rat.cast_zero]

def rationalAverageCoordinateDegree (P : Palette 3 V) (w : V → ℚ) (x : V) : ℚ :=
  (1 / 3 : ℚ) * ∑ s : Fin 3, rationalConditionalDegree P w s x

@[simp] theorem rationalAverageCoordinateDegree_cast (P : Palette 3 V) (w : V → ℚ)
    (x : V) : (rationalAverageCoordinateDegree P w x : ℝ) =
      averageCoordinateDegree P (fun y => (w y : ℝ)) x := by
  simp [rationalAverageCoordinateDegree, averageCoordinateDegree]

def rationalShadowThreshold (q : ℕ) : ℚ := 1 - 3 / q + 3 / (q : ℚ) ^ 2

@[simp] theorem rationalShadowThreshold_cast (q : ℕ) :
    (rationalShadowThreshold q : ℝ) = shadowSelectorThreshold q := by
  simp [rationalShadowThreshold, shadowSelectorThreshold]

def UniformAverageDegreeCertificate {n : ℕ} (P : Palette 3 (Fin n)) (q : ℕ) : Prop :=
  ∀ x, rationalShadowThreshold q < rationalAverageCoordinateDegree P (fun _ => 1 / n) x

instance {n : ℕ} (P : Palette 3 (Fin n)) (q : ℕ) :
    Decidable (UniformAverageDegreeCertificate P q) := by
  unfold UniformAverageDegreeCertificate
  infer_instance

theorem uniformAverageDegreeCertificate_iff {n : ℕ} (P : Palette 3 (Fin n)) (q : ℕ) :
    UniformAverageDegreeCertificate P q ↔
      ∀ x, shadowSelectorThreshold q < averageCoordinateDegree P (uniformFinWeight n) x := by
  unfold UniformAverageDegreeCertificate
  apply forall_congr'
  intro x
  rw [← Rat.cast_lt (K := ℝ)]
  simp only [rationalShadowThreshold_cast, rationalAverageCoordinateDegree_cast,
    Rat.cast_div, Rat.cast_one, Rat.cast_natCast]
  rfl

end SingletonTransfer.Palette
