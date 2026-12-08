module

public import SingletonTransfer.Structure.AnchorLocalLabels
public import SingletonTransfer.Structure.KernelJoinLabelTests
public import Mathlib.Logic.Equiv.Fin.Basic

/-! # Exact independent label moments for recovery tests -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

universe u v
variable {q r : ℕ} {U : Type u}

theorem freshWitness_labelBits (l : FreshVertex q U → JoinLabel q) :
    freshWitness (emptyJoinLabelBits (r := r) (freshEndpoints q) l) ↔
      LabelWitness (fun i => l (Sum.inl (Sum.inl i))) (fun i => l (Sum.inl (Sum.inr i))) := by
  simp only [freshWitness, Truth, emptyJoinLabelBits, freshEndpoints, pairEndpoints, LabelWitness]
  constructor
  · rintro ⟨ha, hp⟩
    exact ⟨fun i => of_decide_eq_true (ha i), fun i j hij =>
      of_decide_eq_false (hp ⟨(i, j), hij⟩)⟩
  · rintro ⟨ha, hp⟩
    exact ⟨fun i => decide_eq_true (ha i), fun p =>
      decide_eq_false (hp p.val.1 p.val.2 p.property)⟩

theorem freshLabel_labelBits (l : FreshVertex q U → JoinLabel q) (u : U) :
    freshLabel (emptyJoinLabelBits (r := r) (freshEndpoints q) l) u =
      firstLow (fun i => SameRoot (l (Sum.inl (Sum.inl i))) (l (Sum.inr u))) := by
  exact firstLow_congr (fun _ => ⟨of_decide_eq_true, decide_eq_true⟩)

def permutedRootLabel (perm : Equiv.Perm (Fin q)) : JoinLabel q → Option (Fin q) :=
  Sum.elim (fun _ => none) (fun c => some (perm.symm c))

theorem permutedRootLabel_eq_some (perm : Equiv.Perm (Fin q)) (l : JoinLabel q) (i : Fin q) :
    permutedRootLabel perm l = some i ↔ l = Sum.inr (perm i) := by
  cases l with
  | inl z => simp [permutedRootLabel]
  | inr c => simp [permutedRootLabel, Equiv.symm_apply_eq]

theorem permutedRootLabel_eq_none (perm : Equiv.Perm (Fin q)) (l : JoinLabel q) :
    permutedRootLabel perm l = none ↔ l = Sum.inl () := by
  cases l with
  | inl z => cases z; simp [permutedRootLabel]
  | inr c => simp [permutedRootLabel]

theorem freshLabel_labelBits_of_rootLabels (l : FreshVertex q U → JoinLabel q)
    (perm : Equiv.Perm (Fin q)) (ha : ∀ i, l (Sum.inl (Sum.inl i)) = Sum.inr (perm i)) (u : U) :
    freshLabel (emptyJoinLabelBits (r := r) (freshEndpoints q) l) u =
      permutedRootLabel perm (l (Sum.inr u)) := by
  rw [freshLabel_labelBits]
  simp_rw [ha]
  cases hl : l (Sum.inr u) with
  | inl z => cases z; exact firstLow_sameRoot_data perm
  | inr c => exact firstLow_sameRoot_root perm c

theorem sum_labelWeight (b w : ℝ) : (∑ l : JoinLabel q, kernelJoinLabelWeight q b w l) =
    b + (q : ℝ) * w := by
  simp [kernelJoinLabelWeight, Fintype.sum_sum_type]

theorem sum_centered_rootWeight (b w : ℝ) (hmass : b + (q : ℝ) * w = 1) (c : Fin q) :
    (∑ l : JoinLabel q, kernelJoinLabelWeight q b w l *
      ((if l = Sum.inr c then (1 : ℝ) else 0) - w)) = 0 := by
  have he (l : JoinLabel q) : kernelJoinLabelWeight q b w l *
      ((if l = Sum.inr c then (1 : ℝ) else 0) - w) =
      (if l = Sum.inr c then kernelJoinLabelWeight q b w l else 0) -
        w * kernelJoinLabelWeight q b w l := by split <;> ring
  simp_rw [he]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, sum_labelWeight, hmass]
  simp [kernelJoinLabelWeight]

theorem sum_weighted_finTwo_product (b w : ℝ) (f g : JoinLabel q → ℝ) :
    (∑ z : Fin 2 → JoinLabel q, (∏ i, kernelJoinLabelWeight q b w (z i)) * (f (z 0) * g (z 1))) =
      (∑ l, kernelJoinLabelWeight q b w l * f l) *
        ∑ l, kernelJoinLabelWeight q b w l * g l := by
  calc
    _ = ∑ p : JoinLabel q × JoinLabel q,
        (kernelJoinLabelWeight q b w p.1 * f p.1) *
        (kernelJoinLabelWeight q b w p.2 * g p.2) := by
      rw [← (finTwoArrowEquiv (JoinLabel q)).sum_comp]
      apply Finset.sum_congr rfl
      intro z _
      simp only [Fin.prod_univ_two]
      change kernelJoinLabelWeight q b w (z 0) * kernelJoinLabelWeight q b w (z 1) *
        (f (z 0) * g (z 1)) =
        (kernelJoinLabelWeight q b w (z 0) * f (z 0)) *
        (kernelJoinLabelWeight q b w (z 1) * g (z 1))
      ring
    _ = _ := by rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

theorem sum_weighted_centered_rootPair (b w : ℝ) (hmass : b + (q : ℝ) * w = 1) (c : Fin q) :
    (∑ z : Fin 2 → JoinLabel q, (∏ i, kernelJoinLabelWeight q b w (z i)) *
      (((if z 0 = Sum.inr c then (1 : ℝ) else 0) - w) *
        ((if z 1 = Sum.inr c then (1 : ℝ) else 0) - w))) = 0 := by
  rw [sum_weighted_finTwo_product b w
    (fun l => (if l = Sum.inr c then (1 : ℝ) else 0) - w)
    (fun l => (if l = Sum.inr c then (1 : ℝ) else 0) - w),
    sum_centered_rootWeight b w hmass c, zero_mul]

theorem sum_weighted_sumLabels {A : Type u} {B : Type v} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (b w : ℝ) (f : (A ⊕ B → JoinLabel q) → ℝ) :
    (∑ l : A ⊕ B → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (l v)) * f l) =
      ∑ a : A → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (a v)) *
        ∑ z : B → JoinLabel q, (∏ v, kernelJoinLabelWeight q b w (z v)) * f (Sum.elim a z) := by
  calc
    _ = ∑ p : (A → JoinLabel q) × (B → JoinLabel q),
        ((∏ v, kernelJoinLabelWeight q b w (p.1 v)) *
          (∏ v, kernelJoinLabelWeight q b w (p.2 v))) * f (Sum.elim p.1 p.2) := by
      rw [← (Equiv.sumArrowEquivProdArrow A B (JoinLabel q)).sum_comp]
      apply Finset.sum_congr rfl
      intro l _
      rw [Fintype.prod_sum_type]
      congr 1
      congr 1
      funext v
      cases v <;> rfl
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro a _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro z _
      ring

end SingletonTransfer.Structure.AnchorWitnessSampling
