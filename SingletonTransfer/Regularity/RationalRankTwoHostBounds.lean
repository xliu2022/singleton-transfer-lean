module

public import SingletonTransfer.Regularity.RationalHostColourApproximation
public import SingletonTransfer.Regularity.RankTwoHostSourceConstruction

/-! The executable forward bounds for the host-compatible pair source. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ComplexPartition

def rationalHostAlphabetBound {m : ℕ} (s : Face 1 (Fin m) → ℕ) : ℕ :=
  max 1 (Finset.univ.sup s)

theorem rationalHostAlphabetBound_eq {m : ℕ} (s : Face 1 (Fin m) → ℕ) :
    rationalHostAlphabetBound s = rankTwoHostAlphabetBound s := rfl

def rationalHostParentBlockScale {m : ℕ} (ρ : ℚ) (s : Face 1 (Fin m) → ℕ) : ℕ :=
  ParentBlocks.rationalParentBlockCount (rationalHostAlphabetBound s) ρ

def rationalHostChildBound (m : ℕ) (ρ : ℚ) (s : Face 1 (Fin m) → ℕ) : ℕ :=
  ParentBlocks.rationalParentCountBound m (rationalHostAlphabetBound s) ρ

theorem rationalHostParentBlockScale_pos {m : ℕ} (ρ : ℚ) (s : Face 1 (Fin m) → ℕ) :
    0 < rationalHostParentBlockScale ρ s := ParentBlocks.rationalParentBlockCount_pos _ _

theorem rationalHostChildBound_pos (m : ℕ) (ρ : ℚ) (s : Face 1 (Fin m) → ℕ) :
    0 < rationalHostChildBound m ρ s := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)

def rationalHostSourceLowerError (m : ℕ) (ρ : ℚ) (ε : ℕ → ℚ) (s : Face 1 (Fin m) → ℕ) : ℚ :=
  rationalFiniteLowerBound (fun t : Fin (rationalHostChildBound m ρ s+1) => ε t.val)

theorem rationalHostSourceLowerError_pos (m : ℕ) (ρ : ℚ) (ε : ℕ → ℚ)
    (hε : ∀ t, 0 < ε t) (s : Face 1 (Fin m) → ℕ) :
    0 < rationalHostSourceLowerError m ρ ε s := rationalFiniteLowerBound_pos _ (fun t => hε t.val)

theorem rationalHostSourceLowerError_le (m : ℕ) (ρ : ℚ) (ε : ℕ → ℚ)
    (s : Face 1 (Fin m) → ℕ) {t : ℕ} (ht : t ≤ rationalHostChildBound m ρ s) :
    rationalHostSourceLowerError m ρ ε s ≤ ε t :=
  rationalFiniteLowerBound_le
    (fun j : Fin (rationalHostChildBound m ρ s+1) => ε j.val) ⟨t, Nat.lt_succ_of_le ht⟩

def rationalHostSourceTestCount (m : ℕ) (ρ : ℚ) (q : ℕ → ℕ) (s : Face 1 (Fin m) → ℕ) : ℕ :=
  max 1 ((Finset.range (rationalHostChildBound m ρ s+1)).sup q)

def rationalHostSourceTolerance (m : ℕ) (ρ : ℚ) (ε : ℕ → ℚ) (s : Face 1 (Fin m) → ℕ) : ℚ :=
  rationalPairParentSourceTolerance (rationalHostParentBlockScale ρ s)
    (rationalHostSourceLowerError m ρ ε s)

theorem rationalHostSourceTolerance_pos (m : ℕ) (ρ : ℚ) (ε : ℕ → ℚ)
    (hε : ∀ t, 0 < ε t) (s : Face 1 (Fin m) → ℕ) :
    0 < rationalHostSourceTolerance m ρ ε s := rationalPairParentSourceTolerance_pos
      (rationalHostParentBlockScale_pos ρ s) (rationalHostSourceLowerError_pos m ρ ε hε s)

def rationalRankTwoSourceHostBound (m c : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (ε : ℕ → ℚ) (q : ℕ → ℕ) : ℕ :=
  rationalHostColourBound c 2 m a (rationalHostSourceTolerance m ρ ε)
    (fun s _ => rationalHostSourceTestCount m ρ q s) ν

theorem rationalRankTwoSourceHostBound_pos (m c : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (ε : ℕ → ℚ) (q : ℕ → ℕ) : 0 < rationalRankTwoSourceHostBound m c a ρ ν ε q :=
  rationalHostColourBound_pos _ _ _ _ _ _ _

def rationalRankTwoSourceChildBound (m c : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (ε : ℕ → ℚ) (q : ℕ → ℕ) : ℕ :=
  max 1 (computableTestScheduleBound (rationalHostChildBound m ρ)
    (rationalRankTwoSourceHostBound m c a ρ ν ε q))

theorem rationalRankTwoSourceChildBound_pos (m c : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (ε : ℕ → ℚ) (q : ℕ → ℕ) : 0 < rationalRankTwoSourceChildBound m c a ρ ν ε q :=
  Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)

theorem rationalRankTwoSourceChildBound_ge (m c : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (ε : ℕ → ℚ) (q : ℕ → ℕ) :
    testScheduleBound (rationalHostChildBound m ρ) (rationalRankTwoSourceHostBound m c a ρ ν ε q) ≤
      rationalRankTwoSourceChildBound m c a ρ ν ε q := by
  rw [rationalRankTwoSourceChildBound, computableTestScheduleBound_eq]
  exact Nat.le_max_right _ _

end SingletonTransfer.Regularity.ComplexPartition
