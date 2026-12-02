module

public import SingletonTransfer.Regularity.InitialVertexPartition

/-!
# Uniform parameters for the initial vertex partition

The block size is the prescribed multiple of `D` below `N / K`. Both the
vertex threshold and the allowed number of blocks are fixed before the host,
its pinned core, and its neighbourhood labels are supplied.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v

/-- The block size used before the strengthened regularity input. -/
def initialBlockSize (N K D : ℕ) : ℕ := D * (N / (K * D))

theorem initialBlockSize_dvd (N K D : ℕ) : D ∣ initialBlockSize N K D :=
  ⟨N / (K * D), rfl⟩

theorem mul_initialBlockSize_le (N K D : ℕ) :
    K * initialBlockSize N K D ≤ N := by
  simpa only [initialBlockSize, Nat.mul_assoc] using Nat.mul_div_le N (K * D)

theorem initialBlockSize_pos {N K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    (hN : K * D ≤ N) : 0 < initialBlockSize N K D :=
  Nat.mul_pos hD (Nat.div_pos hN (Nat.mul_pos hK hD))

/-- The lower half of the block-size interval, with no fractions. -/
theorem le_two_mul_initialBlockSize {N K D : ℕ} (hK : 0 < K) (hD : 0 < D)
    (hN : K * D ≤ N) : N ≤ 2 * K * initialBlockSize N K D := by
  have hq : 1 ≤ N / (K * D) := Nat.div_pos hN (Nat.mul_pos hK hD)
  have hKD : K * D ≤ K * initialBlockSize N K D := by
    simpa only [initialBlockSize, Nat.mul_assoc, Nat.mul_one] using
      Nat.mul_le_mul_left (K * D) hq
  have hmod := Nat.mod_lt N (Nat.mul_pos hK hD)
  have hsum : N % (K * D) + K * initialBlockSize N K D = N := by
    simpa only [initialBlockSize, Nat.mul_assoc] using Nat.mod_add_div N (K * D)
  nlinarith

theorem initialBlockSize_le_div {N K D : ℕ} (hK : 0 < K) :
    initialBlockSize N K D ≤ N / K := by
  apply (Nat.le_div_iff_mul_le hK).mpr
  simpa only [Nat.mul_comm] using mul_initialBlockSize_le N K D

/-- An explicit threshold depending only on the fixed parameters. -/
def initialVertexThreshold (K D L : ℕ) : ℕ := 2 * K * D + 2 * K * L

theorem initialVertexThreshold_pos {K D L : ℕ} (hK : 0 < K) (hD : 0 < D) :
    0 < initialVertexThreshold K D L := by
  have : 0 < 2 * K * D := Nat.mul_pos (Nat.mul_pos (by decide) hK) hD
  exact lt_of_lt_of_le this (Nat.le_add_right _ _)

theorem initialBlockSize_ge_core_bound {N K D L : ℕ} (hK : 0 < K) (hD : 0 < D)
    (hN : initialVertexThreshold K D L ≤ N) : L ≤ initialBlockSize N K D := by
  have hKD : K * D ≤ N := by
    dsimp only [initialVertexThreshold] at hN
    nlinarith
  have hNL : 2 * K * L ≤ N := by
    exact (Nat.le_add_left _ _).trans hN
  exact Nat.le_of_mul_le_mul_left
    (hNL.trans (le_two_mul_initialBlockSize hK hD hKD)) (by omega)

namespace InitialVertexPartition

variable {X : Type u} {C : Type v} [Fintype X] [Fintype C] [DecidableEq X]
    {S : Finset X} {f : X → C} {h : ℕ}

theorem count_le_of_volume (P : InitialVertexPartition S f h) {T : ℕ}
    (hN : Fintype.card X ≤ T * h) : P.count ≤ T := by
  apply Nat.le_of_mul_le_mul_right (c := h) ?_ P.size_pos
  calc
    P.count * h ≤ P.count * h + P.exceptional.card := Nat.le_add_right _ _
    _ = Fintype.card X := P.count_mul_size_add_exceptional
    _ ≤ T * h := hN

theorem min_count_le (P : InitialVertexPartition S f h) {t₀ K : ℕ}
    (hcore : S.card ≤ h) (hvolume : K * h ≤ Fintype.card X)
    (hK : t₀ + Fintype.card C + 1 ≤ K) : t₀ ≤ P.count := by
  have hR : P.exceptional.card ≤ (Fintype.card C + 1) * h := by
    calc
      P.exceptional.card ≤ S.card + Fintype.card C * (h - 1) := P.exceptional_bound
      _ ≤ h + Fintype.card C * h :=
        Nat.add_le_add hcore (Nat.mul_le_mul_left _ (Nat.sub_le h 1))
      _ = (Fintype.card C + 1) * h := by ring
  have htotal : K * h ≤ (P.count + Fintype.card C + 1) * h := by
    calc
      K * h ≤ Fintype.card X := hvolume
      _ = P.count * h + P.exceptional.card := P.count_mul_size_add_exceptional.symm
      _ ≤ P.count * h + (Fintype.card C + 1) * h := Nat.add_le_add_left hR _
      _ = (P.count + Fintype.card C + 1) * h := by ring
  have := Nat.le_of_mul_le_mul_right htotal P.size_pos
  omega

theorem retained_dvd (P : InitialVertexPartition S f h) {D : ℕ} (hD : D ∣ h) :
    D ∣ P.retained.card := by
  rw [P.retained_card]
  exact dvd_mul_of_dvd_right hD P.count

/-- The exceptional proportion bound after the fixed colour budget is chosen. -/
theorem exceptional_le_mul (P : InitialVertexPartition S f h) {K b : ℕ} {ρ : ℝ}
    (hK : 0 < K) (hcore : S.card ≤ h) (hcolours : Fintype.card C ≤ b)
    (hvolume : K * h ≤ Fintype.card X) (hρ : (b + 1 : ℝ) ≤ ρ * K) :
    (P.exceptional.card : ℝ) ≤ ρ * Fintype.card X := by
  have hR : P.exceptional.card ≤ (b + 1) * h := by
    calc
      P.exceptional.card ≤ S.card + Fintype.card C * (h - 1) := P.exceptional_bound
      _ ≤ h + b * h := Nat.add_le_add hcore
        (Nat.mul_le_mul hcolours (Nat.sub_le h 1))
      _ = (b + 1) * h := by ring
  have hρnonneg : 0 ≤ ρ := by
    have hKreal : (0 : ℝ) < K := by exact_mod_cast hK
    have hb : (0 : ℝ) < b + 1 := by positivity
    exact le_of_lt ((mul_pos_iff_of_pos_right hKreal).mp (hb.trans_le hρ))
  have hvolumeReal : (K : ℝ) * h ≤ Fintype.card X := by exact_mod_cast hvolume
  calc
    (P.exceptional.card : ℝ) ≤ ((b + 1 : ℕ) : ℝ) * h := by exact_mod_cast hR
    _ = (b + 1 : ℝ) * h := by push_cast; rfl
    _ ≤ (ρ * K) * h := mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg _)
    _ = ρ * ((K : ℝ) * h) := by ring
    _ ≤ ρ * Fintype.card X := mul_le_mul_of_nonneg_left hvolumeReal hρnonneg

end InitialVertexPartition

/-- All structural and arithmetic requirements hold uniformly above the explicit
threshold. The host, core, and colouring are chosen afterwards. -/
theorem exists_initialVertexPartition_bound
    (t₀ K D L b : ℕ) (hK : 0 < K) (hD : 0 < D) (hbudget : t₀ + b + 1 ≤ K)
    (X : Type u) (C : Type v) [Fintype X] [Fintype C] [DecidableEq X]
    (hcolours : Fintype.card C ≤ b)
    (hN : initialVertexThreshold K D L ≤ Fintype.card X)
    (S : Finset X) (hS : S.card ≤ L) (f : X → C) :
    ∃ P : InitialVertexPartition S f (initialBlockSize (Fintype.card X) K D),
      t₀ ≤ P.count ∧ P.count ≤ 2 * K ∧
      D ∣ initialBlockSize (Fintype.card X) K D ∧ D ∣ P.retained.card ∧
      K * initialBlockSize (Fintype.card X) K D ≤ Fintype.card X ∧
      Fintype.card X ≤ 2 * K * initialBlockSize (Fintype.card X) K D ∧
      L ≤ initialBlockSize (Fintype.card X) K D := by
  have hKD : K * D ≤ Fintype.card X := by
    dsimp only [initialVertexThreshold] at hN
    nlinarith
  have hsize := initialBlockSize_pos hK hD hKD
  obtain ⟨P⟩ := nonempty_initialVertexPartition S f hsize
  have hL := initialBlockSize_ge_core_bound hK hD hN
  have hupper := mul_initialBlockSize_le (Fintype.card X) K D
  have hlower := le_two_mul_initialBlockSize hK hD hKD
  have hdiv := initialBlockSize_dvd (Fintype.card X) K D
  exact ⟨P, P.min_count_le (hS.trans hL) hupper (by omega),
    P.count_le_of_volume hlower, hdiv, P.retained_dvd hdiv, hupper, hlower, hL⟩

/-- Given a discarded-mass budget, choose the block-count and size thresholds
before any actual host, pinned core, or neighbourhood labels. -/
theorem exists_initialVertexPartition_parameters
    (t₀ L D b : ℕ) (hD : 0 < D) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K N₀ : ℕ, 0 < K ∧ 0 < N₀ ∧ t₀ + b + 1 ≤ K ∧
      (b + 1 : ℝ) ≤ ρ * K ∧ N₀ = initialVertexThreshold K D L ∧
      ∀ (X : Type u) (C : Type v) [Fintype X] [Fintype C] [DecidableEq X],
        Fintype.card C ≤ b → N₀ ≤ Fintype.card X →
        ∀ S : Finset X, S.card ≤ L → ∀ f : X → C,
          ∃ P : InitialVertexPartition S f (initialBlockSize (Fintype.card X) K D),
            t₀ ≤ P.count ∧ P.count ≤ 2 * K ∧
            D ∣ initialBlockSize (Fintype.card X) K D ∧ D ∣ P.retained.card ∧
            (P.exceptional.card : ℝ) ≤ ρ * Fintype.card X ∧
            K * initialBlockSize (Fintype.card X) K D ≤ Fintype.card X ∧
            Fintype.card X ≤ 2 * K * initialBlockSize (Fintype.card X) K D ∧
            L ≤ initialBlockSize (Fintype.card X) K D := by
  obtain ⟨K', hK'⟩ := exists_nat_gt ((b + 1 : ℝ) / ρ)
  let K := max (t₀ + b + 1) K'
  have hbudget : t₀ + b + 1 ≤ K := Nat.le_max_left _ _
  have hK : 0 < K := by omega
  have hKrho : (b + 1 : ℝ) ≤ ρ * K := by
    have hKreal : (K' : ℝ) ≤ K := by exact_mod_cast (Nat.le_max_right (t₀ + b + 1) K')
    have := (div_le_iff₀ hρ).mp (hK'.le.trans hKreal)
    simpa only [mul_comm] using this
  refine ⟨K, initialVertexThreshold K D L, hK,
    initialVertexThreshold_pos hK hD, hbudget, hKrho, rfl, ?_⟩
  intro X C _ _ _ hcolours hN S hS f
  obtain ⟨P, htlo, hthi, hdiv, hret, hupper, hlower, hL⟩ :=
    exists_initialVertexPartition_bound t₀ K D L b hK hD hbudget
      X C hcolours hN S hS f
  exact ⟨P, htlo, hthi, hdiv, hret,
    P.exceptional_le_mul hK (hS.trans hL) hcolours hupper hKrho,
    hupper, hlower, hL⟩

/-- The block-count scale can be fixed before the regularity input supplies
its divisibility constant. Only the host-order threshold depends on that
later constant, so there is no circular parameter dependence. -/
theorem exists_initialVertexPartition_parameters_before_divisibility
    (t₀ L b : ℕ) {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ K : ℕ, 0 < K ∧ t₀ + b + 1 ≤ K ∧ (b + 1 : ℝ) ≤ ρ * K ∧
      ∀ D : ℕ, 0 < D → ∃ N₀ : ℕ, 0 < N₀ ∧
        N₀ = initialVertexThreshold K D L ∧
        ∀ (X : Type u) (C : Type v) [Fintype X] [Fintype C] [DecidableEq X],
          Fintype.card C ≤ b → N₀ ≤ Fintype.card X →
          ∀ S : Finset X, S.card ≤ L → ∀ f : X → C,
            ∃ P : InitialVertexPartition S f (initialBlockSize (Fintype.card X) K D),
              t₀ ≤ P.count ∧ P.count ≤ 2 * K ∧
              D ∣ initialBlockSize (Fintype.card X) K D ∧ D ∣ P.retained.card ∧
              (P.exceptional.card : ℝ) ≤ ρ * Fintype.card X ∧
              K * initialBlockSize (Fintype.card X) K D ≤ Fintype.card X ∧
              Fintype.card X ≤ 2 * K * initialBlockSize (Fintype.card X) K D ∧
              L ≤ initialBlockSize (Fintype.card X) K D := by
  obtain ⟨K', hK'⟩ := exists_nat_gt ((b + 1 : ℝ) / ρ)
  let K := max (t₀ + b + 1) K'
  have hbudget : t₀ + b + 1 ≤ K := Nat.le_max_left _ _
  have hK : 0 < K := by omega
  have hKrho : (b + 1 : ℝ) ≤ ρ * K := by
    have hKreal : (K' : ℝ) ≤ K := by exact_mod_cast (Nat.le_max_right (t₀ + b + 1) K')
    have := (div_le_iff₀ hρ).mp (hK'.le.trans hKreal)
    simpa only [mul_comm] using this
  refine ⟨K, hK, hbudget, hKrho, ?_⟩
  intro D hD
  refine ⟨initialVertexThreshold K D L, initialVertexThreshold_pos hK hD, rfl, ?_⟩
  intro X C _ _ _ hcolours hN S hS f
  obtain ⟨P, htlo, hthi, hdiv, hret, hupper, hlower, hL⟩ :=
    exists_initialVertexPartition_bound t₀ K D L b hK hD hbudget
      X C hcolours hN S hS f
  exact ⟨P, htlo, hthi, hdiv, hret,
    P.exceptional_le_mul hK (hS.trans hL) hcolours hupper hKrho,
    hupper, hlower, hL⟩

end SingletonTransfer.Regularity
