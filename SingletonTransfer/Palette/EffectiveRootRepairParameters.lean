module

public import SingletonTransfer.Density.EffectiveTernaryRemoval
public import SingletonTransfer.Palette.EffectiveRootPatternTestability
public import SingletonTransfer.Palette.RootPatternCatalogue
public import SingletonTransfer.Regularity.RationalRankTwoSchedules

/-! Finite executable envelopes for the weighted root-pattern repair.
The numerical cutoff depends only on the label count, the maximum pattern
order and the rational deletion allowance. -/

@[expose] public section

namespace SingletonTransfer.Palette
open Regularity WeightedPartite

/-- The computable size of the entire raw labelled pattern catalogue. -/
def effectiveRootRepairRawSize (q H : ℕ) : ℕ := Fintype.card (RootPatternData q H)

/-- A common positive threshold over every ternary graph of order at most H.
Zero-order graphs are irrelevant to nonempty forbidden patterns. -/
def effectiveBoundedTernaryRemovalModulus (H : ℕ) (a : ℚ) : ℚ :=
  rationalFiniteLowerBound fun s : Fin (H+1) =>
    if 0 < s.val then
      rationalFiniteLowerBound (fun F : KGraph 3 (Fin s.val) =>
        effectiveTernaryWeightedRemovalModulus F a)
    else 1

theorem effectiveBoundedTernaryRemovalModulus_pos (H : ℕ) {a : ℚ} (ha : 0 < a) :
    0 < effectiveBoundedTernaryRemovalModulus H a := by
  apply rationalFiniteLowerBound_pos
  intro s
  split
  · rename_i hs
    exact rationalFiniteLowerBound_pos _ (fun F => effectiveTernaryWeightedRemovalModulus_pos F hs ha)
  · norm_num

theorem effectiveBoundedTernaryRemovalModulus_le (H : ℕ) (a : ℚ)
    {h : ℕ} (hh : 0 < h) (hH : h ≤ H) (F : KGraph 3 (Fin h)) :
    effectiveBoundedTernaryRemovalModulus H a ≤ effectiveTernaryWeightedRemovalModulus F a := by
  have h₁ := rationalFiniteLowerBound_le
    (fun s : Fin (H+1) => if 0 < s.val then
      rationalFiniteLowerBound (fun G : KGraph 3 (Fin s.val) =>
        effectiveTernaryWeightedRemovalModulus G a) else 1)
    ⟨h,Nat.lt_succ_of_le hH⟩
  simp only [hh, ↓reduceIte] at h₁
  exact h₁.trans (rationalFiniteLowerBound_le _ F)

def effectiveRootPatternEditBudget (q H : ℕ) (θ : ℚ) : ℚ :=
  θ/((effectiveRootRepairRawSize q H : ℚ)+1)

def effectiveRootNetworkEditBudget (q H : ℕ) (θ : ℚ) : ℚ :=
  effectiveRootPatternEditBudget q H θ/((H : ℚ)^3+1)

def effectiveRootRepairCopyTolerance (q H : ℕ) (θ : ℚ) : ℚ :=
  effectiveBoundedTernaryRemovalModulus H (effectiveRootNetworkEditBudget q H θ)

def effectiveRootRepairTestTolerance (q H : ℕ) (θ : ℚ) : ℚ :=
  effectiveRootRepairCopyTolerance q H θ/((H+1 : ℕ)^H : ℕ)

theorem effectiveRootPatternEditBudget_pos (q H : ℕ) {θ : ℚ} (hθ : 0 < θ) :
    0 < effectiveRootPatternEditBudget q H θ := div_pos hθ (by positivity)

theorem effectiveRootNetworkEditBudget_pos (q H : ℕ) {θ : ℚ} (hθ : 0 < θ) :
    0 < effectiveRootNetworkEditBudget q H θ :=
  div_pos (effectiveRootPatternEditBudget_pos q H hθ) (by positivity)

theorem effectiveRootRepairCopyTolerance_pos (q H : ℕ) {θ : ℚ} (hθ : 0 < θ) :
    0 < effectiveRootRepairCopyTolerance q H θ :=
  effectiveBoundedTernaryRemovalModulus_pos H (effectiveRootNetworkEditBudget_pos q H hθ)

theorem effectiveRootRepairTestTolerance_pos (q H : ℕ) {θ : ℚ} (hθ : 0 < θ) :
    0 < effectiveRootRepairTestTolerance q H θ :=
  div_pos (effectiveRootRepairCopyTolerance_pos q H hθ) (by positivity)

universe u v
variable {ι : Type u} {W : ι → Type v}

/-- A computable local root-repair cutoff. The forbidden data enter only
through the separately checked common order bound H. -/
def effectiveRootRepairBound (_A : ∀ i, Palette 3 (W i))
    (q H : ℕ) {θ : ℚ} (hθ : 0 < θ) : ℕ :=
  effectiveRootPatternBound q H (effectiveRootRepairTestTolerance_pos q H hθ)

end SingletonTransfer.Palette
