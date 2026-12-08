module

public import SingletonTransfer.Structure.AnchorPartition
public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Topology.Algebra.Order.Field

/-!
# Selecting a good actual finite anchor tuple

The probability and the weighted loss are exact uniform counts of the
manuscript's witness event.  Finite averaging produces a witness whose loss
is at most the conditional mean.  Positive limiting witness probability and
vanishing weighted loss therefore give a concrete sequence of good choices.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped BigOperators Topology

universe u
attribute [local instance] Classical.propDecidable
variable {k q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def anchorWitnessProbability (G : KGraph k V) (θ : ℝ) : ℝ :=
  ((anchorWitnesses (q := q) G θ).card : ℝ) / (Fintype.card V : ℝ) ^ (2 * q)

def anchorWeightedLoss (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ) : ℝ :=
  (∑ p ∈ anchorWitnesses G θ, L p.1) / (Fintype.card V : ℝ) ^ (2 * q)

theorem anchorWitnessProbability_nonneg (G : KGraph k V) (θ : ℝ) :
    0 ≤ anchorWitnessProbability (q := q) G θ := by
  unfold anchorWitnessProbability
  positivity

theorem anchorWeightedLoss_nonneg (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ)
    (hL : ∀ a, 0 ≤ L a) : 0 ≤ anchorWeightedLoss G θ L := by
  apply div_nonneg _ (by positivity)
  exact Finset.sum_nonneg fun p _ => hL p.1

/-- Positive witness probability gives a real witness below its conditional mean. -/
theorem exists_anchor_le_conditionalMean (G : KGraph k V) (θ : ℝ)
    (L : (Fin q → V) → ℝ) (hp : 0 < anchorWitnessProbability (q := q) G θ) :
    ∃ a u : Fin q → V, AnchorWitness G θ a u ∧
      L a ≤ anchorWeightedLoss G θ L / anchorWitnessProbability (q := q) G θ := by
  have hcard : 0 < ((anchorWitnesses (q := q) G θ).card : ℝ) := by
    by_contra! h
    have hz : (anchorWitnesses (q := q) G θ).card = 0 :=
      Nat.eq_zero_of_le_zero (by exact_mod_cast h)
    simp only [anchorWitnessProbability, hz, Nat.cast_zero, zero_div, lt_self_iff_false] at hp
  have hset : (anchorWitnesses (q := q) G θ).Nonempty := Finset.card_pos.mp (Nat.cast_pos.mp hcard)
  have hden : (Fintype.card V : ℝ) ^ (2 * q) ≠ 0 := by
    intro hz
    simp only [anchorWitnessProbability, hz, div_zero, lt_self_iff_false] at hp
  obtain ⟨p, hpW, hpL⟩ := Finset.exists_le_of_expect_le
    (s := anchorWitnesses (q := q) G θ) (f := fun p => L p.1) hset le_rfl
  rw [Finset.expect_eq_sum_div_card] at hpL
  refine ⟨p.1, p.2, (mem_anchorWitnesses _ _ _).mp hpW, ?_⟩
  have he : anchorWeightedLoss G θ L / anchorWitnessProbability (q := q) G θ =
      (∑ p ∈ anchorWitnesses G θ, L p.1) / (anchorWitnesses (q := q) G θ).card := by
    unfold anchorWeightedLoss anchorWitnessProbability
    field_simp [hden, ne_of_gt hcard]
  rwa [he]

/-- A useful finite form with a prescribed error budget. -/
theorem exists_anchor_of_weightedLoss_le (G : KGraph k V) (θ : ℝ)
    (L : (Fin q → V) → ℝ) (hp : 0 < anchorWitnessProbability (q := q) G θ)
    {ε : ℝ} (hL : anchorWeightedLoss G θ L ≤ ε * anchorWitnessProbability (q := q) G θ) :
    ∃ a u : Fin q → V, AnchorWitness G θ a u ∧ L a ≤ ε := by
  obtain ⟨a, u, hw, ha⟩ := exists_anchor_le_conditionalMean G θ L hp
  exact ⟨a, u, hw, ha.trans ((div_le_iff₀ hp).mpr hL)⟩

/-- Select an actual good witness whenever the witness event has positive probability. -/
def selectedAnchors (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ) :
    Option ((Fin q → V) × (Fin q → V)) :=
  if hp : 0 < anchorWitnessProbability (q := q) G θ then
    some (Classical.choose (exists_anchor_le_conditionalMean G θ L hp),
      Classical.choose (Classical.choose_spec (exists_anchor_le_conditionalMean G θ L hp)))
  else none

def selectedAnchorLabel (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ) : V → Option (Fin q) :=
  fun x => (selectedAnchors G θ L).elim none (fun p => anchorLabel G θ p.1 x)

def selectedAnchorLoss (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ) : ℝ :=
  (selectedAnchors G θ L).elim 0 (fun p => L p.1)

theorem selectedAnchors_good (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ)
    (hp : 0 < anchorWitnessProbability (q := q) G θ) :
    ∃ a u : Fin q → V, selectedAnchors G θ L = some (a, u) ∧
      AnchorWitness G θ a u ∧
      L a ≤ anchorWeightedLoss G θ L / anchorWitnessProbability (q := q) G θ := by
  refine ⟨_, _, ?_, Classical.choose_spec
    (Classical.choose_spec (exists_anchor_le_conditionalMean G θ L hp))⟩
  simp only [selectedAnchors, dite_eq_left hp]

theorem selectedAnchorLoss_nonneg (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ)
    (hL : ∀ a, 0 ≤ L a) : 0 ≤ selectedAnchorLoss G θ L := by
  unfold selectedAnchorLoss
  cases selectedAnchors G θ L with
  | none => exact le_refl 0
  | some p => exact hL p.1

theorem selectedAnchorLoss_le (G : KGraph k V) (θ : ℝ) (L : (Fin q → V) → ℝ)
    (hp : 0 < anchorWitnessProbability (q := q) G θ) :
    selectedAnchorLoss G θ L ≤ anchorWeightedLoss G θ L / anchorWitnessProbability (q := q) G θ := by
  obtain ⟨a, u, hs, _, hL⟩ := selectedAnchors_good G θ L hp
  simpa only [selectedAnchorLoss, hs, Option.elim_some] using hL

/-- The finite conditional-mean selection gives an actual vanishing-loss sequence. -/
theorem tendsto_selectedAnchorLoss {N : ℕ → ℕ} (G : (j : ℕ) → KGraph k (Fin (N j)))
    (θ : ℝ) (L : (j : ℕ) → (Fin q → Fin (N j)) → ℝ)
    (hL : ∀ j a, 0 ≤ L j a) {p : ℝ} (hp : 0 < p)
    (hprob : Tendsto (fun j => anchorWitnessProbability (q := q) (G j) θ) atTop (nhds p))
    (hloss : Tendsto (fun j => anchorWeightedLoss (G j) θ (L j)) atTop (nhds 0)) :
    Tendsto (fun j => selectedAnchorLoss (G j) θ (L j)) atTop (nhds 0) := by
  have hpos : ∀ᶠ j in atTop, 0 < anchorWitnessProbability (q := q) (G j) θ :=
    hprob.eventually (lt_mem_nhds hp)
  have hupper : ∀ᶠ j in atTop, selectedAnchorLoss (G j) θ (L j) ≤
      anchorWeightedLoss (G j) θ (L j) / anchorWitnessProbability (q := q) (G j) θ := by
    filter_upwards [hpos] with j hj
    exact selectedAnchorLoss_le (G j) θ (L j) hj
  apply squeeze_zero' (Eventually.of_forall fun j =>
    selectedAnchorLoss_nonneg (G j) θ (L j) (hL j)) hupper
  convert hloss.div hprob (ne_of_gt hp) using 1
  simp

end SingletonTransfer.KGraph
