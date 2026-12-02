module

public import SingletonTransfer.Constructions.LinearTensorSections

/-!
# Genuine product-cut counting for linear systems of bounded tensors

Replace the actual edge tensors one at a time. After the other variables
are fixed, linearity makes every remaining factor a one-variable product,
so each replacement costs one absolute cut error. The final bound depends
only on the number of constraints, not on any coordinate alphabet.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteConstraints

open WeightedKernel Regularity
open scoped BigOperators

universe u v w
attribute [local instance] Classical.propDecidable

variable {J : Type u} {V : Type v} {E : Type w}
  [Fintype J] [DecidableEq J] [Fintype V] [Nonempty V] [DecidableEq E]

def tensorCount (μ : J → V → ℝ) (A : E → Finset J)
    (R : ∀ e, (A e → V) → ℝ) (T : Finset E) : ℝ :=
  mean (piWeight μ) (fun x => ∏ e ∈ T, R e (fun i : A e => x i.val))

def hybridTensor (A : E → Finset J) (R S : ∀ e, (A e → V) → ℝ)
    (U : Finset E) (e : E) : (A e → V) → ℝ := if e ∈ U then S e else R e

theorem abs_tensorCount_hybrid_insert_le
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (A : E → Finset J) (R S : ∀ e, (A e → V) → ℝ)
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1)
    (hS : ∀ e x, S e x ∈ Set.Icc (0 : ℝ) 1)
    (T U : Finset E) (e : E) (heT : e ∈ T) (heU : e ∉ U)
    (hA : (A e).Nonempty)
    (hlinear : ∀ b ∈ T, b ≠ e → ((A b) ∩ A e).card ≤ 1)
    {ε : ℝ} (hcut : ProductCutBound (fun i : A e => μ i.val)
      (fun x => R e x - S e x) ε) :
    |tensorCount μ A (hybridTensor A R S U) T -
      tensorCount μ A (hybridTensor A R S (insert e U)) T| ≤ ε := by
  let D : T.erase e → Finset J := fun b => A b.val
  let P : T.erase e → (J → V) → ℝ := fun b x =>
    hybridTensor A R S U b.val (fun i : A b.val => x i.val)
  have hP (b : T.erase e) : RealSupportedOn (D b) (P b) :=
    realSupportedOn_local (A b.val) (hybridTensor A R S U b.val)
  have hbound (b : T.erase e) (x : J → V) : P b x ∈ Set.Icc (0 : ℝ) 1 := by
    dsimp only [P, hybridTensor]
    split_ifs
    · exact hS b.val _
    · exact hR b.val _
  have hinter (b : T.erase e) : ((D b) ∩ A e).card ≤ 1 :=
    hlinear b.val (Finset.mem_erase.mp b.property).2 (Finset.mem_erase.mp b.property).1
  have hexpand (W : ∀ b, (A b → V) → ℝ) (x : J → V) :
      (∏ b ∈ T, W b (fun i : A b => x i.val)) =
        W e (fun i : A e => x i.val) *
          ∏ b : T.erase e, W b.val (fun i : A b.val => x i.val) := by
    rw [Finset.prod_coe_sort (T.erase e) (fun b => W b (fun i : A b => x i.val))]
    exact (Finset.mul_prod_erase T (fun b => W b (fun i : A b => x i.val)) heT).symm
  have hpoint (x : J → V) :
      (∏ b ∈ T, hybridTensor A R S U b (fun i : A b => x i.val)) -
        (∏ b ∈ T, hybridTensor A R S (insert e U) b (fun i : A b => x i.val)) =
          (R e (fun i : A e => x i.val) - S e (fun i : A e => x i.val)) *
            ∏ b, P b x := by
    rw [hexpand, hexpand]
    have hother : (∏ b : T.erase e,
        hybridTensor A R S (insert e U) b.val (fun i : A b.val => x i.val)) =
          ∏ b, P b x := by
      apply Finset.prod_congr rfl
      intro b _
      have hbe : b.val ≠ e := (Finset.mem_erase.mp b.property).1
      simp only [hybridTensor, P, Finset.mem_insert, hbe, false_or]
    rw [hother]
    simp only [hybridTensor, heU, ite_false, Finset.mem_insert_self, ite_true]
    change R e (fun i => x i.val) * (∏ b, P b x) -
      S e (fun i => x i.val) * (∏ b, P b x) = _
    ring
  rw [tensorCount, tensorCount, ← mean_sub]
  simp_rw [hpoint]
  exact abs_mean_linear_interaction_le μ hμ (A e) hA _ hcut D P hP hbound hinter

/-- The actual two tensor counts differ by at most one cut error per
linearly intersecting support. -/
theorem abs_tensorCount_sub_le
    (μ : J → V → ℝ) (hμ : ∀ j, Palette.IsProbabilityWeight (μ j))
    (A : E → Finset J) (R S : ∀ e, (A e → V) → ℝ)
    (hR : ∀ e x, R e x ∈ Set.Icc (0 : ℝ) 1)
    (hS : ∀ e x, S e x ∈ Set.Icc (0 : ℝ) 1)
    (T : Finset E) (hA : ∀ e ∈ T, (A e).Nonempty)
    (hlinear : ∀ e ∈ T, ∀ b ∈ T, e ≠ b → ((A e) ∩ A b).card ≤ 1)
    {ε : ℝ} (hcut : ∀ e ∈ T, ProductCutBound (fun i : A e => μ i.val)
      (fun x => R e x - S e x) ε) :
    |tensorCount μ A R T - tensorCount μ A S T| ≤ (T.card : ℝ) * ε := by
  have hempty : tensorCount μ A (hybridTensor A R S ∅) T = tensorCount μ A R T := by
    simp only [tensorCount, hybridTensor, Finset.notMem_empty, ite_false]
  have hmain : ∀ U : Finset E, U ⊆ T →
      |tensorCount μ A R T - tensorCount μ A (hybridTensor A R S U) T| ≤
        (U.card : ℝ) * ε := by
    intro U
    induction U using Finset.induction_on with
    | empty =>
      intro _
      rw [hempty, sub_self, abs_zero, Finset.card_empty, Nat.cast_zero, zero_mul]
    | @insert e U heU ih =>
      intro hUT
      have heT : e ∈ T := hUT (Finset.mem_insert_self _ _)
      have hU : U ⊆ T := fun b hb => hUT (Finset.mem_insert_of_mem hb)
      have hstep := abs_tensorCount_hybrid_insert_le μ hμ A R S hR hS T U e heT heU
        (hA e heT) (fun b hb hbe => hlinear b hb e heT hbe) (hcut e heT)
      calc
        _ ≤ |tensorCount μ A R T - tensorCount μ A (hybridTensor A R S U) T| +
            |tensorCount μ A (hybridTensor A R S U) T -
              tensorCount μ A (hybridTensor A R S (insert e U)) T| := abs_sub_le _ _ _
        _ ≤ (U.card : ℝ)*ε + ε := add_le_add (ih hU) hstep
        _ = _ := by rw [Finset.card_insert_of_notMem heU, Nat.cast_add, Nat.cast_one]; ring
  have hfinal : tensorCount μ A (hybridTensor A R S T) T = tensorCount μ A S T := by
    unfold tensorCount
    congr 1
    funext x
    exact Finset.prod_congr rfl fun e he => by simp only [hybridTensor, he, ite_true]
  simpa only [hfinal] using hmain T (Finset.Subset.refl T)

end SingletonTransfer.FiniteConstraints
