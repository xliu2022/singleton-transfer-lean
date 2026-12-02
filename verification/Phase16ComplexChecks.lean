module

public import SingletonTransfer.Regularity.ComplexCountingTests
public import SingletonTransfer.Regularity.CompleteComplexFaces
public import SingletonTransfer.Regularity.FiberFaceTests

/-!
End-to-end counting checks with exact discrepancies. In the main example
each unary relation has density 1/2, while the pair relation has conditional
density 1 in its singleton lower domain. The actual count is therefore
4*(1/2)^2*1=1. The zero errors are supplied as genuine discrepancies.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.LocalVertices SingletonTransfer.Regularity.PartiteComplex
open scoped BigOperators

namespace Phase16ComplexChecks

attribute [local instance] Classical.propDecidable

local instance : DecidableEq (Fin 2) := fun a b => Classical.propDecidable (a = b)

def R (X : Finset (Fin 2)) : Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X) :=
  {fun _ => 0}

def H : Finset (Finset (Fin 2)) := completeFaces 2
def d (X : Finset (Fin 2)) : ℝ := if X.card = 1 then 1 / 2 else 1

theorem one_test_empty_or_univ {X : Finset (Fin 2)} (hX : X.card = 1)
    (B : Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X))
    (hB : FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card (Fin 2)) B) :
    B = ∅ ∨ B = Finset.univ := by
  obtain ⟨S, hS⟩ := (FacePartition.faceTest_one_iff_cliqueDomain
    (by omega) (⟨X, rfl⟩ : Face X.card (Fin 2)) B).mp hB
  by_cases hb : B.Nonempty
  · right
    apply Finset.eq_univ_iff_forall.mpr
    intro a
    obtain ⟨a₀, ha₀⟩ := hb
    rw [← hS] at ha₀ ⊢
    apply (mem_cliqueDomain S X a).mpr
    intro Z hZ
    have he : restrict hZ a = restrict hZ a₀ := by
      funext i
      have hz : Z.val = ∅ := Finset.card_eq_zero.mp (by rw [Z.property, hX])
      exact False.elim ((Finset.nonempty_iff_ne_empty.mp ⟨i.val, i.property⟩) hz)
    rw [he]
    exact (mem_cliqueDomain S X a₀).mp ha₀ Z hZ
  · exact Or.inl (Finset.not_nonempty_iff_eq_empty.mp hb)

theorem zero_mem_lower (X : Finset (Fin 2)) :
    (fun _ => (0 : Fin 2)) ∈ lowerDomain R X := by
  apply (mem_lowerDomain R X _).mpr
  intro Y hYX _ _
  simp only [R, Finset.mem_singleton]
  rfl

theorem pair_lower_eq (X : Finset (Fin 2)) (hX : X.card = 2) :
    lowerDomain R X = R X := by
  ext a
  constructor
  · intro ha
    apply Finset.mem_singleton.mpr
    funext i
    have hsub : ({i.val} : Finset (Fin 2)) ⊆ X := by
      intro j hj
      exact (Finset.mem_singleton.mp hj) ▸ i.property
    have hi := (mem_lowerDomain R X a).mp ha {i.val} hsub
      (by simp) (by simp [hX])
    have he := Finset.mem_singleton.mp hi
    exact congrFun he ⟨i.val, by simp⟩
  · intro ha
    have he := Finset.mem_singleton.mp ha
    subst a
    exact zero_mem_lower X

theorem unary_card (X : Finset (Fin 2)) (hX : X.card = 1) :
    Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 2) X) = 2 := by
  simp [LocalVertices, hX]

theorem hdisc (X : Finset (Fin 2)) (hX : X ∈ H) :
    DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card (Fin 2))) (d X) 0 := by
  have hsize := (mem_completeFaces 2 X).mp hX
  intro B hB hBΩ
  by_cases hcard : X.card = 1
  · rcases one_test_empty_or_univ hcard B hB with rfl | rfl
    · simp [discrepancy]
    · simp only [discrepancy, Finset.inter_univ, R, Finset.card_singleton,
        Finset.card_univ, unary_card X hcard, d, hcard, ite_true]
      norm_num
  · have htwo : X.card = 2 := by omega
    have hsub : B ⊆ R X := by rwa [pair_lower_eq X htwo] at hBΩ
    have hi : R X ∩ B = B := Finset.inter_eq_right.mpr hsub
    simp only [discrepancy, hi, d, hcard, ite_false, one_mul, sub_self, abs_zero, zero_mul]
    exact le_rfl

theorem densities (X : Finset (Fin 2)) (_hX : X ∈ H) : d X ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : X.card = 1 <;> norm_num [d, h]

theorem density_product : (∏ X ∈ H, d X) = (1 / 4 : ℝ) := by
  change (∏ X ∈ completeFaces (I := Fin 2) 2,
    (fun j : ℕ => if j = 1 then (1 / 2 : ℝ) else 1) X.card) = 1 / 4
  rw [prod_completeFaces_by_card (I := Fin 2) 2
    (fun j : ℕ => if j = 1 then (1 / 2 : ℝ) else 1)]
  have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
  rw [hIcc]
  norm_num

-- 1. The actual two-point complex count follows from the proved counting theorem.
example : (globalDomain R H).card = 1 := by
  have h := card_globalDomain_approx_product_full_of_discrepancy R H d (fun _ => 0)
    (completeFaces_positive 2) (completeFaces_downClosed 2) densities
    (by intro X hX; exact le_rfl) hdisc
  rw [density_product] at h
  norm_num only [Finset.sum_const_zero, zero_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat] at h
  have he : ((globalDomain R H).card : ℝ) = 1 := by
    have hh := abs_le.mp h
    linarith
  exact_mod_cast he

-- 2. The exact discrepancy version yields an actual satisfying assignment.
example : (globalDomain R H).Nonempty := by
  apply globalDomain_nonempty_of_discrepancy_error_lt_product R H d (fun _ => 0)
    (completeFaces_positive 2) (completeFaces_downClosed 2) densities
    (by intro X hX; exact le_rfl) hdisc
  rw [density_product]
  norm_num

-- 3. An empty face pattern retains all four actual cluster assignments.
example : (globalDomain R ∅).card = 4 := by
  have h := card_globalDomain_approx_product_full_of_discrepancy R ∅ (fun _ => 1)
    (fun _ => 0) (by simp) downClosed_empty (by simp) (by simp) (by simp)
  norm_num only [Finset.prod_empty, Finset.sum_empty, one_mul, zero_mul,
    Fintype.card_fun, Fintype.card_fin, Nat.reducePow, Nat.cast_ofNat] at h
  have he : ((globalDomain R ∅).card : ℝ) = 4 := by
    have hh := abs_le.mp h
    linarith
  exact_mod_cast he

-- 4. Empty clusters are allowed in the counting statement itself.
example : (globalDomain (fun X : Finset (Fin 2) =>
    (∅ : Finset (LocalVertices (fun _ : Fin 2 => Fin 0) X))) H).card = 0 := by
  let R₀ (X : Finset (Fin 2)) : Finset (LocalVertices (fun _ : Fin 2 => Fin 0) X) := ∅
  have hd₀ : ∀ X ∈ H, (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num
  have hr₀ : ∀ X ∈ H, DiscrepancyOn (R₀ X) (lowerDomain R₀ X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card (Fin 2))) 0 0 := by
    intro X _ B _ _
    simp [discrepancy, R₀]
  have h := card_globalDomain_approx_product_full_of_discrepancy R₀ H (fun _ => 0)
    (fun _ => 0) (completeFaces_positive 2) (completeFaces_downClosed 2) hd₀
    (by intro X hX; exact le_rfl) hr₀
  norm_num only [Finset.sum_const_zero, zero_mul, Fintype.card_fun,
    Fintype.card_fin, Nat.reducePow, Nat.cast_zero, mul_zero, sub_zero] at h
  have he : ((globalDomain R₀ H).card : ℝ) = 0 := by
    have hh := abs_le.mp h
    linarith
  exact_mod_cast he

end Phase16ComplexChecks
