module

public import SingletonTransfer.Structure.AnchorLoss
public import SingletonTransfer.Structure.AnchorLocalLabels
public import SingletonTransfer.Density.FacePrefixAveraging
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact finite averaging identities used by the anchor loss -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

open scoped BigOperators
attribute [local instance] Classical.propDecidable
universe u v w
variable {A : Type u} {B : Type v} {V : Type w} [Fintype A] [Fintype B] [Fintype V]

theorem finiteMean_add (f g : A → ℝ) :
    finiteMean (fun a => f a + g a) = finiteMean f + finiteMean g := by
  simp only [finiteMean, Finset.sum_add_distrib, add_div]

theorem finiteMean_sub (f g : A → ℝ) :
    finiteMean (fun a => f a - g a) = finiteMean f - finiteMean g := by
  simp only [finiteMean, Finset.sum_sub_distrib, sub_div]

theorem finiteMean_const [Nonempty A] (c : ℝ) : finiteMean (fun _ : A => c) = c := by
  have h : (Fintype.card A : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [finiteMean, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  field_simp

theorem finiteMean_zero : finiteMean (fun _ : A => (0 : ℝ)) = 0 := by
  simp [finiteMean]

theorem finiteMean_const_mul (c : ℝ) (f : A → ℝ) :
    finiteMean (fun a => c * f a) = c * finiteMean f := by
  simp only [finiteMean, ← Finset.mul_sum]
  ring

theorem finiteMean_mul_const (f : A → ℝ) (c : ℝ) :
    finiteMean (fun a => f a * c) = finiteMean f * c := by
  simp only [finiteMean, ← Finset.sum_mul]
  ring

theorem finiteMean_prod_mul (f : A → ℝ) (g : B → ℝ) :
    finiteMean (fun p : A × B => f p.1 * g p.2) = finiteMean f * finiteMean g := by
  rw [← finiteMean_prod]
  simp only [finiteMean_const_mul, finiteMean_mul_const]

theorem finiteMean_sumArrow [DecidableEq A] [DecidableEq B] (h : (A → V) → (B → V) → ℝ) :
    finiteMean (fun f : A ⊕ B → V => h (fun a => f (Sum.inl a)) (fun b => f (Sum.inr b))) =
      finiteMean (fun a : A → V => finiteMean (fun b : B → V => h a b)) := by
  exact (finiteMean_equiv (Equiv.sumArrowEquivProdArrow A B V)
    (fun p => h p.1 p.2)).trans (finiteMean_prod (fun p : (A → V) × (B → V) => h p.1 p.2)).symm

theorem finiteMean_finTwo_mul (f g : V → ℝ) :
    finiteMean (fun x : Fin 2 → V => f (x 0) * g (x 1)) = finiteMean f * finiteMean g := by
  exact (finiteMean_equiv (finTwoArrowEquiv V)
    (fun p => f p.1 * g p.2)).trans (finiteMean_prod_mul f g)

end SingletonTransfer.SamplingProbability

namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph SamplingProbability
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {r q N : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [DecidableEq V] [Fintype T] [DecidableEq T]

omit [Fintype T] [DecidableEq T] in
theorem finiteLocalTest_eq_mean (A : KGraph (r + 3) V) (endpoints : T → Hypergraphon.MomentAttachment.Pair V)
    (G : KGraph (r + 3) (Fin N)) (θ : ℝ) (test : (A.edges ⊕ T → Bool) → ℝ) :
    finiteLocalTest A endpoints G θ test =
      finiteMean (fun f : V → Fin N => test (finiteThresholdBits A endpoints G θ f)) := by
  simp only [finiteLocalTest, finiteMean, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]

theorem anchorWeightedLoss_eq_mean (G : KGraph (r + 3) (Fin N)) (θ : ℝ)
    (L : (Fin q → Fin N) → ℝ) :
    anchorWeightedLoss G θ L = finiteMean
      (fun p : (Fin q → Fin N) × (Fin q → Fin N) => if AnchorWitness G θ p.1 p.2 then L p.1 else 0) := by
  simp only [anchorWeightedLoss, anchorWitnesses, Finset.sum_filter, finiteMean,
    Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Nat.cast_mul, Nat.cast_pow,
    two_mul, pow_add]

theorem finiteMean_labelFiber (label : Fin N → Option (Fin q)) (i : Fin q) :
    finiteMean (fun x : Fin N => if label x = some i then (1 : ℝ) else 0) =
      ((labelFiber label (some i)).card : ℝ) / N := by
  simp only [finiteMean, Finset.sum_boole, labelFiber, Fintype.card_fin]

theorem finiteMean_centered_labelFiber (hN : 0 < N) (label : Fin N → Option (Fin q))
    (i : Fin q) (w : ℝ) :
    finiteMean (fun x : Fin N => (if label x = some i then (1 : ℝ) else 0) - w) =
      ((labelFiber label (some i)).card : ℝ) / N - w := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  rw [finiteMean_sub, finiteMean_labelFiber, finiteMean_const]

theorem finiteMean_pair_centered_labelFiber (hN : 0 < N) (label : Fin N → Option (Fin q))
    (i : Fin q) (w : ℝ) :
    finiteMean (fun x : Fin 2 → Fin N =>
      ((if label (x 0) = some i then (1 : ℝ) else 0) - w) *
      ((if label (x 1) = some i then (1 : ℝ) else 0) - w)) =
        (((labelFiber label (some i)).card : ℝ) / N - w) ^ 2 := by
  rw [finiteMean_finTwo_mul (fun x => (if label x = some i then (1 : ℝ) else 0) - w)
    (fun x => (if label x = some i then (1 : ℝ) else 0) - w),
    finiteMean_centered_labelFiber hN, pow_two]

end SingletonTransfer.Structure.AnchorWitnessSampling
