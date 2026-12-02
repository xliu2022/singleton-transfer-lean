module

public import SingletonTransfer.Regularity.RationalRankTwoHostBounds
public import SingletonTransfer.Regularity.HostHierarchyConstructionBound

/-! The complete executable forward complexity at hierarchy rank two. -/

@[expose] public section

namespace SingletonTransfer.Regularity

open ComplexPartition

def rationalBaseSubdivision (t₀ : ℕ) (ν : ℚ) : ℕ :=
  max 1 (max t₀ (⌊2/ν⌋₊+1))

def rationalBaseDiscard (ρ : ℚ) : ℚ := min (ρ/2) (1/4)

def rationalPairAlphabet (c : ℕ) (ν : ℚ) : ℕ :=
  max 2 (⌊(4*(c : ℚ))/ν⌋₊+1)

def rationalRankTwoAlphabet (M j : ℕ) : ℕ := if j=2 then M else 1

theorem rationalRankTwoAlphabet_eq (M : ℕ) : rationalRankTwoAlphabet M = rankTwoAlphabet M := rfl

theorem rationalBaseSubdivision_pos (t₀ : ℕ) (ν : ℚ) : 0 < rationalBaseSubdivision t₀ ν :=
  Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)

theorem rationalBaseSubdivision_floor {m : ℕ} (hm : 0 < m) (t₀ : ℕ) (ν : ℚ) :
    max m t₀ ≤ m*rationalBaseSubdivision t₀ ν := by
  have hs := rationalBaseSubdivision_pos t₀ ν
  have ht : t₀ ≤ rationalBaseSubdivision t₀ ν :=
    (Nat.le_max_left _ _).trans (Nat.le_max_right _ _)
  apply max_le
  · nlinarith
  · exact ht.trans (by nlinarith)

theorem rationalBaseSubdivision_reciprocal {m : ℕ} (hm : 0 < m) (t₀ : ℕ)
    {ν : ℚ} (hν : 0 < ν) : 1/(m*rationalBaseSubdivision t₀ ν : ℕ) ≤ ν/2 := by
  have hs := rationalBaseSubdivision_pos t₀ ν
  have hmS : 0 < m*rationalBaseSubdivision t₀ ν := Nat.mul_pos hm hs
  have hf : (2 : ℚ)/ν < (⌊2/ν⌋₊+1 : ℕ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one ((2 : ℚ)/ν)
  have hb : ⌊2/ν⌋₊+1 ≤ m*rationalBaseSubdivision t₀ ν := by
    have hle : ⌊2/ν⌋₊+1 ≤ rationalBaseSubdivision t₀ ν :=
      (Nat.le_max_right _ _).trans (Nat.le_max_right _ _)
    exact hle.trans (by nlinarith)
  have he := (div_lt_iff₀ hν).mp (hf.trans_le (Nat.cast_le.mpr hb))
  apply (div_le_iff₀ (Nat.cast_pos.mpr hmS)).mpr
  nlinarith only [he]

theorem rationalBaseDiscard_pos {ρ : ℚ} (hρ : 0 < ρ) : 0 < rationalBaseDiscard ρ :=
  lt_min (div_pos hρ (by norm_num)) (by norm_num)

theorem rationalBaseDiscard_lt_one (ρ : ℚ) : rationalBaseDiscard ρ < 1 :=
  (min_le_right _ _).trans_lt (by norm_num)

theorem rationalBaseDiscard_total (ρ : ℚ) : rationalBaseDiscard ρ+rationalBaseDiscard ρ ≤ ρ := by
  have hle : rationalBaseDiscard ρ ≤ ρ/2 := min_le_left _ _
  linarith

theorem rationalPairAlphabet_pos (c : ℕ) (ν : ℚ) : 0 < rationalPairAlphabet c ν :=
  (by decide : 0 < 2).trans_le (Nat.le_max_left _ _)

theorem rationalPairAlphabet_ratio (c : ℕ) {ν : ℚ} (hν : 0 < ν) :
    2*(c : ℚ)/rationalPairAlphabet c ν ≤ ν/2 := by
  have hf : 4*(c : ℚ)/ν < (⌊(4*(c : ℚ))/ν⌋₊+1 : ℕ) := by
    simpa only [Nat.cast_add,Nat.cast_one] using Nat.lt_floor_add_one (4*(c : ℚ)/ν)
  have hb := hf.trans_le (Nat.cast_le.mpr (Nat.le_max_right 2 _))
  have hm : 0 < rationalPairAlphabet c ν := rationalPairAlphabet_pos c ν
  have he := (div_lt_iff₀ hν).mp hb
  apply (div_le_iff₀ (Nat.cast_pos.mpr hm)).mpr
  change 4*(c : ℚ) < (rationalPairAlphabet c ν : ℕ)*ν at he
  nlinarith only [he]

/-- All numerical choices used by the actual rank-one hierarchy constructor. -/
def rationalHostHierarchyOneBound (c m t₀ : ℕ) (a : ℕ → ℕ) (ν ρ : ℚ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ)
    (σ : (ℕ → ℕ) → ℕ → ℚ) : ℕ :=
  let s := rationalBaseSubdivision t₀ ν
  let ρ₀ := rationalBaseDiscard ρ
  let M := rationalPairAlphabet c (ν/2)
  let b := rationalRankTwoAlphabet M
  let ν₀ := (ν/2)*(1-ρ₀)^2/2
  let η := fun t => δ b t 2
  let ε := rationalRankTwoSourceSchedule c M η (σ b)
  max (rationalRankTwoSourceChildBound (m*s) c a ρ₀ ν₀ ε (q b)) (max 1 M)

theorem rationalHostHierarchyOneBound_pos (c m t₀ : ℕ) (a : ℕ → ℕ) (ν ρ : ℚ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ)
    (σ : (ℕ → ℕ) → ℕ → ℚ) : 0 < rationalHostHierarchyOneBound c m t₀ a ν ρ q δ σ :=
  (rationalRankTwoSourceChildBound_pos _ _ _ _ _ _ _).trans_le (Nat.le_max_left _ _)

end SingletonTransfer.Regularity
