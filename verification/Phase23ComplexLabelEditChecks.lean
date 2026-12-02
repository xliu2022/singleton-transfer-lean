module

public import SingletonTransfer.Regularity.ComplexLabelEdits
public import SingletonTransfer.Regularity.UniformHierarchyEdits

/-!
Kernel checks for exact cylinder multiplicities, an empty outside class,
and a genuine change confined to the upper face. The last example uses
the propagated edit budget to show that the lower ambient stays fixed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase23ComplexLabelEditChecks

open scoped BigOperators symmDiff
open LocalVertices PartiteComplex ComplexPartition

attribute [local instance] Classical.propDecidable

local instance (n : ℕ) : DecidableEq (Fin n) := fun a b => Classical.propDecidable (a = b)

-- 1. Fixing one of the two choices on a single coordinate leaves four extensions.
example : (globalCylinder (V := fun _ : Fin 3 => Fin 2) {0}
    {fun _ => (0 : Fin 2)}).card = 4 := by
  classical
  rw [card_globalCylinder]
  simp [LocalVertices, Fintype.card_pi]

-- 2. An empty outside class gives no extensions, even though the empty face has one choice.
example : (localCylinder (V := fun _ : Fin 1 => Fin 0) Finset.univ ∅ Finset.univ).card = 0 := by
  classical
  rw [card_localCylinder (Finset.empty_subset _)]
  simp [LocalVertices]

private def allZero : Labeling (fun _ : Fin 2 => Fin 2) 2 (fun _ => 2) where
  label _ _ := 0

private def changedTop : Labeling (fun _ : Fin 2 => Fin 2) 2 (fun _ => 2) where
  label Y _ := if Y.val.card = 2 then 1 else 0

private def zeroProfile : Profile (Fin 2) 2 (fun _ => 2) := fun _ => 0

-- 3. Recolouring every top pair changes its relation but none of its lower domain.
example : lowerDomain (relation allZero zeroProfile) Finset.univ =
      lowerDomain (relation changedTop zeroProfile) Finset.univ ∧
    relation allZero zeroProfile Finset.univ ≠ relation changedTop zeroProfile Finset.univ := by
  classical
  let η : ↥(completeFaces (I := Fin 2) 2) → ℝ :=
    fun Y => if Y.val.card = 2 then 1 else 0
  have hedit (Y : ↥(completeFaces (I := Fin 2) 2)) :
      ((changedLabels (allZero.label Y) (changedTop.label Y)).card : ℝ) ≤
        η Y * Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 2) Y.val) := by
    by_cases hY : Y.val.card = 2
    · simp only [η, hY, ite_true, one_mul]
      exact_mod_cast Finset.card_le_univ _
    · have hlabel : allZero.label Y = changedTop.label Y := by
        funext x
        simp [allZero, changedTop, hY]
      simp [hlabel, η, hY]
  have hzero :
      (∑ Y ∈ (Finset.univ.filter (fun Y : ↥(completeFaces (I := Fin 2) 2) =>
        Y.val ⊆ Finset.univ ∧ Y.val.card < (Finset.univ : Finset (Fin 2)).card)), η Y) = 0 := by
    apply Finset.sum_eq_zero
    intro Y hY
    have hcard := (Finset.mem_filter.mp hY).2.2
    simp only [Finset.card_univ, Fintype.card_fin] at hcard
    have hne : Y.val.card ≠ 2 := by omega
    simp [η, hne]
  constructor
  · have hbound := lowerDomain_relation_edit_bound allZero changedTop zeroProfile
      Finset.univ η hedit
    rw [hzero, zero_mul] at hbound
    have hcard : (lowerDomain (relation allZero zeroProfile) Finset.univ ∆
        lowerDomain (relation changedTop zeroProfile) Finset.univ).card = 0 := by
      apply Nat.eq_zero_of_le_zero
      exact_mod_cast hbound
    exact Finset.symmDiff_eq_empty.mp (Finset.card_eq_zero.mp hcard)
  · let x : LocalVertices (fun _ : Fin 2 => Fin 2) Finset.univ := fun _ => 0
    have hx : x ∈ relation allZero zeroProfile Finset.univ := by
      rw [mem_relation]
      intro Y hY
      rfl
    have hnot : x ∉ relation changedTop zeroProfile Finset.univ := by
      intro hm
      let Y : ↥(completeFaces (I := Fin 2) 2) :=
        ⟨Finset.univ, by simp [mem_completeFaces]⟩
      have h := (mem_relation changedTop zeroProfile Finset.univ x).mp hm Y
        (Finset.Subset.refl _)
      norm_num [changedTop, zeroProfile, Y] at h
    intro hsame
    exact hnot (hsame ▸ hx)

private def binaryPairs (j : ℕ) : ℕ := if j = 1 then 1 else 2

-- 4. One positive tolerance works before all actual finite vertex classes
-- and both pair labelings; both resulting profile fibers retain density 3/16.
example : ∃ θ : ℝ, 0 < θ ∧
    ∀ (V : Fin 2 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (P Q : Labeling V 2 binaryPairs),
      RegularCells P (fun _ => 1) (fun _ => 1 / 128) →
      (∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
        θ * Fintype.card (LocalVertices V Y.val)) →
      RegularCells Q (fun _ => 1) (fun _ => 1 / 2) ∧
      ∀ p : Profile (Fin 2) 2 binaryPairs,
        (3 / 16 : ℝ) * Fintype.card (∀ i, V i) ≤ (fiber Q p).card ∧
        (fiber Q p).Nonempty := by
  have ha1 : binaryPairs 1 = 1 := by simp [binaryPairs]
  have ha : ∀ j ∈ Finset.Icc 2 2, 0 < binaryPairs j := by
    intro j hj
    have hj2 : j = 2 := by
      simp only [Finset.mem_Icc] at hj
      omega
    subst j
    norm_num [binaryPairs]
  have hcard : Fintype.card (Profile (Fin 2) 2 binaryPairs) = 2 := by
    rw [card_profile_from_two (Fin 2) 2 binaryPairs ha1]
    norm_num [binaryPairs]
  obtain ⟨θ, hθ, h⟩ := exists_uniform_hierarchy_edit_tolerance
    (I := Fin 2) 2 binaryPairs (fun _ => 1) (fun _ => 1 / 128) (fun _ => 1 / 2)
    ha1 ha (by intros; norm_num) (by intros; norm_num) (by intros; norm_num)
    (σ := 1 / 4) (by norm_num) (by norm_num [hcard]) (by intros; norm_num [hcard])
  refine ⟨θ, hθ, ?_⟩
  intro V _ _ P Q hreg hedit
  have hout := h V P Q hreg hedit
  norm_num only [hcard, Nat.cast_ofNat, sub_div, div_div] at hout
  convert hout using 1

end SingletonTransfer.Regularity.Phase23ComplexLabelEditChecks
