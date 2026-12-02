module

public import SingletonTransfer.Regularity.RationalRebalanceTolerance
public import SingletonTransfer.Regularity.RationalParentBlocks
public import SingletonTransfer.Regularity.ExplicitScheduledRankTwoApproximation
public import SingletonTransfer.Regularity.ExplicitVolumeFreeScheduledRebalance
public import SingletonTransfer.Regularity.PairParentSourceRegularity

/-! Every forward tolerance in the rank-two host construction is a
computable positive rational function of the preceding finite parameters. -/

@[expose] public section

namespace SingletonTransfer.Regularity

universe u

def rationalFiniteLowerBound {J : Type u} [Fintype J] (f : J → ℚ) : ℚ :=
  (Finset.univ : Finset (Option J)).inf' ⟨none, Finset.mem_univ _⟩
    (fun j => j.elim 1 f)

theorem rationalFiniteLowerBound_pos {J : Type u} [Fintype J] (f : J → ℚ)
    (hf : ∀ j, 0 < f j) : 0 < rationalFiniteLowerBound f := by
  apply (Finset.lt_inf'_iff (f := fun j : Option J => j.elim (1 : ℚ) f)
    ⟨none, Finset.mem_univ _⟩).mpr
  intro j _
  cases j with
  | none => norm_num
  | some j => exact hf j

theorem rationalFiniteLowerBound_le {J : Type u} [Fintype J] (f : J → ℚ) (j : J) :
    rationalFiniteLowerBound f ≤ f j :=
  Finset.inf'_le (fun i : Option J => i.elim 1 f) (Finset.mem_univ (some j))

def rationalColourSourceTolerance (c M : ℕ) (γ : ℚ) : ℚ :=
  γ^2/(2*((c : ℚ)*((M : ℚ)+2)+1))

theorem rationalColourSourceTolerance_pos (c M : ℕ) {γ : ℚ} (hγ : 0 < γ) :
    0 < rationalColourSourceTolerance c M γ := by
  unfold rationalColourSourceTolerance
  positivity

theorem rationalColourSourceTolerance_cast (c M : ℕ) (γ : ℚ) :
    (rationalColourSourceTolerance c M γ : ℝ) = RandomSplit.colourSourceTolerance c M γ := by
  simp only [rationalColourSourceTolerance, RandomSplit.colourSourceTolerance,
    Rat.cast_div, Rat.cast_pow, Rat.cast_mul, Rat.cast_add, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

def rationalRankTwoSourceSchedule (c M : ℕ) (η σ : ℕ → ℚ) (t : ℕ) : ℚ :=
  rationalColourSourceTolerance c M
    (min (η t) (σ t/((t.choose 2 : ℚ)*(M : ℚ)^t.choose 2+1)))

theorem rationalRankTwoSourceSchedule_pos (c M : ℕ) (η σ : ℕ → ℚ)
    (hη : ∀ t, 0 < η t) (hσ : ∀ t, 0 < σ t) (t : ℕ) :
    0 < rationalRankTwoSourceSchedule c M η σ t :=
  rationalColourSourceTolerance_pos c M (lt_min (hη t) (div_pos (hσ t) (by positivity)))

theorem rationalRankTwoSourceSchedule_cast (c M : ℕ) (η σ : ℕ → ℚ) (t : ℕ) :
    (rationalRankTwoSourceSchedule c M η σ t : ℝ) =
      ComplexPartition.rankTwoSourceSchedule c M (fun j => (η j : ℝ)) (fun j => (σ j : ℝ)) t := by
  simp only [rationalRankTwoSourceSchedule, rationalColourSourceTolerance_cast,
    ComplexPartition.rankTwoSourceSchedule, ComplexPartition.rankTwoCountingWeight,
    Rat.cast_min, Rat.cast_div, Rat.cast_add, Rat.cast_mul, Rat.cast_natCast,
    Rat.cast_pow, Rat.cast_one]

def rationalPairParentSourceTolerance (K : ℕ) (ε : ℚ) : ℚ :=
  min (1/(2*(K : ℚ))^2) (ε*(1/(2*(K : ℚ))^2)/2)

theorem rationalPairParentSourceTolerance_pos {K : ℕ} (hK : 0 < K)
    {ε : ℚ} (hε : 0 < ε) : 0 < rationalPairParentSourceTolerance K ε := by
  unfold rationalPairParentSourceTolerance
  positivity

theorem rationalPairParentSourceTolerance_cast (K : ℕ) (ε : ℚ) :
    (rationalPairParentSourceTolerance K ε : ℝ) = pairParentSourceTolerance K ε := by
  simp only [rationalPairParentSourceTolerance, pairParentSourceTolerance,
    Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_one]

def rationalVolumeFreeSourceTolerance (c H : ℕ) (γ ν : ℚ) : ℚ :=
  rationalCoarseRebalanceTolerance c (min (γ/2) (1/2)) (ν/(2*((H : ℚ)+1)))

theorem rationalVolumeFreeSourceTolerance_pos (c H : ℕ) {γ ν : ℚ}
    (hγ : 0 < γ) (hν : 0 < ν) : 0 < rationalVolumeFreeSourceTolerance c H γ ν :=
  rationalCoarseRebalanceTolerance_pos c
    (lt_min (div_pos hγ (by norm_num)) (by norm_num)) (div_pos hν (by positivity))

theorem rationalVolumeFreeSourceTolerance_cast (c H : ℕ) (γ ν : ℚ) :
    (rationalVolumeFreeSourceTolerance c H γ ν : ℝ) = volumeFreeSourceTolerance c H γ ν := by
  simp only [rationalVolumeFreeSourceTolerance, rationalCoarseRebalanceTolerance_cast,
    volumeFreeSourceTolerance, Rat.cast_min, Rat.cast_div, Rat.cast_mul, Rat.cast_add,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_one]

def rationalVolumeFreeSourceSchedule (c k m : ℕ)
    (γ : (Face (k-1) (Fin m) → ℕ) → ℚ) (ν : ℚ)
    (a : Face (k-1) (Fin m) → ℕ) : ℚ :=
  rationalVolumeFreeSourceTolerance c ((Finset.univ.sup a)^k) (γ a) ν

theorem rationalVolumeFreeSourceSchedule_pos (c k m : ℕ)
    (γ : (Face (k-1) (Fin m) → ℕ) → ℚ) {ν : ℚ}
    (hγ : ∀ a, 0 < γ a) (hν : 0 < ν) (a : Face (k-1) (Fin m) → ℕ) :
    0 < rationalVolumeFreeSourceSchedule c k m γ ν a :=
  rationalVolumeFreeSourceTolerance_pos c _ (hγ a) hν

theorem rationalVolumeFreeSourceSchedule_cast (c k m : ℕ)
    (γ : (Face (k-1) (Fin m) → ℕ) → ℚ) (ν : ℚ) (a : Face (k-1) (Fin m) → ℕ) :
    (rationalVolumeFreeSourceSchedule c k m γ ν a : ℝ) =
      FacePartition.volumeFreeSourceSchedule c k m (fun b => (γ b : ℝ)) ν a :=
  rationalVolumeFreeSourceTolerance_cast c _ (γ a) ν

end SingletonTransfer.Regularity
