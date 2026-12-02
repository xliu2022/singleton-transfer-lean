module

public import SingletonTransfer.Regularity.RankHostGeometry

/-!
# Finite numerical configurations of arbitrary-rank host geometries

The first two coordinates record the actual class count and outside
alphabet. Each remaining coordinate records the alphabet at that rank.
Unused alphabet entries are canonically one, so the finite configuration
recovers the entire alphabet function, including every future entry.
Class orders are scheduled separately backwards.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

universe u v

variable {r : ℕ} {Host : Type v}

/-- The concrete finite configuration, with one coordinate for each
active rank and two for the actual index and outside sets. -/
def configuration (S : RankHostGeometry.{u, v} r Host) (j : Fin (r + 2)) : ℕ :=
  if j.val = 0 then Fintype.card S.Index
  else if j.val = 1 then Fintype.card S.Outside else S.alphabet j.val

@[simp] theorem configuration_zero (S : RankHostGeometry.{u, v} r Host) :
    S.configuration 0 = Fintype.card S.Index := rfl

@[simp] theorem configuration_one (S : RankHostGeometry.{u, v} r Host) :
    S.configuration 1 = Fintype.card S.Outside := rfl

theorem configuration_rank (S : RankHostGeometry.{u, v} r Host)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 (r + 1)) :
    S.configuration ⟨j, by have := (Finset.mem_Icc.mp hj).2; omega⟩ = S.alphabet j := by
  have h0 : j ≠ 0 := by have := (Finset.mem_Icc.mp hj).1; omega
  have h1 : j ≠ 1 := by have := (Finset.mem_Icc.mp hj).1; omega
  simp only [configuration, h0, h1, ↓reduceIte]

theorem configuration_le_complexity (S : RankHostGeometry.{u, v} r Host)
    (j : Fin (r + 2)) : S.configuration j ≤ S.complexity := by
  unfold configuration
  split
  · exact S.index_card_le_complexity
  · split
    · exact S.outside_card_le_complexity
    · exact S.alphabet_le_complexity j.val

theorem configuration_le_of_complexity_le (S : RankHostGeometry.{u, v} r Host)
    {t : ℕ} (ht : S.complexity ≤ t) : ∀ j, S.configuration j ≤ t :=
  fun j => (S.configuration_le_complexity j).trans ht

theorem complexity_le_of_configuration_le (S : RankHostGeometry.{u, v} r Host)
    {t : ℕ} (ht : ∀ j, S.configuration j ≤ t) : S.complexity ≤ t := by
  refine max_le (ht 0) (max_le (ht 1) ?_)
  apply Finset.sup_le
  intro j hj
  rw [← S.configuration_rank hj]
  exact ht _

theorem complexity_le_iff_configuration_le (S : RankHostGeometry.{u, v} r Host)
    {t : ℕ} : S.complexity ≤ t ↔ ∀ j, S.configuration j ≤ t :=
  ⟨S.configuration_le_of_complexity_le, S.complexity_le_of_configuration_le⟩

@[simp] theorem max_one_configuration_zero (S : RankHostGeometry.{u, v} r Host) :
    max 1 (S.configuration 0) = Fintype.card S.Index := max_eq_right S.index_pos

/-- A positive normalized alphabet is assigned even to numerical boxes
which do not represent an actual geometry. -/
def configurationAlphabet (r : ℕ) (z : Fin (r + 2) → ℕ) (j : ℕ) : ℕ :=
  if hj : j ∈ Finset.Icc 2 (r + 1) then
    max 1 (z ⟨j, by have := (Finset.mem_Icc.mp hj).2; omega⟩)
  else 1

theorem configurationAlphabet_pos (z : Fin (r + 2) → ℕ) (j : ℕ) :
    0 < configurationAlphabet r z j := by
  unfold configurationAlphabet
  split
  · exact Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
  · exact Nat.zero_lt_one

theorem configurationAlphabet_normalized (z : Fin (r + 2) → ℕ)
    (j : ℕ) (hj : j ∉ Finset.Icc 2 (r + 1)) :
    configurationAlphabet r z j = 1 := by
  simp only [configurationAlphabet, hj, ↓reduceDIte]

@[simp] theorem configurationAlphabet_one (z : Fin (r + 2) → ℕ) :
    configurationAlphabet r z 1 = 1 :=
  configurationAlphabet_normalized z 1 (by simp)

/-- The full alphabet, rather than only its current entries, is exactly
recovered from an actual geometry's finite configuration. -/
@[simp] theorem configurationAlphabet_configuration (S : RankHostGeometry.{u, v} r Host) :
    configurationAlphabet r S.configuration = S.alphabet := by
  funext j
  unfold configurationAlphabet
  split
  next hj =>
    rw [S.configuration_rank hj]
    exact max_eq_right (S.alphabet_pos j hj)
  next hj =>
    exact (S.alphabet_normalized j hj).symm

end SingletonTransfer.Regularity.RankHostGeometry
