module

public import SingletonTransfer.Constructions.BoundedRootPinning
public import SingletonTransfer.Constructions.EffectiveRootPinningBudget
public import Mathlib.Data.Rat.Floor

/-!
# Executable bounds for genuine root-pinning witnesses

The rational gap supplies a computable denominator, sample size and pair
allowance. Their correctness yields the same actual finite forced-root
configuration, with the bound fixed before every palette and weight.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w z
variable {ι : Type w} {W : ι → Type z}

def rootPinningDenominator (κ : ℚ) : ℕ := ⌊16 / κ^2⌋₊ + 1

def effectiveRootPinningSize (q : ℕ) (κ : ℚ) : ℕ :=
  1 + (q+1) * rootPinningSampleSize q (rootPinningDenominator κ)

def effectiveRootPinningTolerance (q : ℕ) (κ : ℚ) : ℚ :=
  rootPinningPairTolerance q (rootPinningDenominator κ)

theorem effectiveRootPinningSize_pos (q : ℕ) (κ : ℚ) :
    0 < effectiveRootPinningSize q κ := by unfold effectiveRootPinningSize; omega

theorem effectiveRootPinningTolerance_pos (q : ℕ) (κ : ℚ) :
    0 < effectiveRootPinningTolerance q κ := rootPinningPairTolerance_pos _ _

theorem rootPinningDenominator_bounds {κ : ℚ} (hκ : 0 < κ) :
    1 ≤ rootPinningDenominator κ ∧
      1 / (rootPinningDenominator κ : ℝ) ≤ (κ : ℝ)^2/16 := by
  have hT : 1 ≤ rootPinningDenominator κ := by unfold rootPinningDenominator; omega
  have hTR : (0 : ℝ) < rootPinningDenominator κ := Nat.cast_pos.mpr (by omega)
  have hκR : (0 : ℝ) < κ := Rat.cast_pos.mpr hκ
  have hQ : 16 / κ^2 < (rootPinningDenominator κ : ℚ) := by
    simpa only [rootPinningDenominator, Nat.cast_add, Nat.cast_one] using
      Nat.lt_floor_add_one (16 / κ^2)
  have hR : 16 / (κ : ℝ)^2 < rootPinningDenominator κ := by exact_mod_cast hQ
  have hmul := (div_lt_iff₀ (sq_pos_of_pos hκR)).mp hR
  refine ⟨hT, (div_le_iff₀ hTR).mpr ?_⟩
  nlinarith only [hmul]

attribute [local instance] Classical.propDecidable

theorem effectiveRootPinning_spec (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    {κ : ℚ} (hκ : 0 < κ) (hκone : κ ≤ 1)
    (D : Type u) (V : Type v) [Fintype D] [Fintype V]
    (P : Palette 3 D) (Q : Palette 3 V) (f : Hom P Q) (c : V)
    (ν : D → ℝ) (α : ℝ)
    (hcap : deficientCoordinateCapacity A ≤ α) (hα : α ≤ 1-(κ : ℝ))
    (hν : IsProbabilityWeight ν)
    (hdata : P.CoordinateDegreeAtLeast ν (α-(κ : ℝ)^2/32))
    (hbad : ∀ s : Fin 3, mean (piWeight (fun _ : Fin 2 => ν))
      (fun a => if Fin.insertNth s c ![f (a 0), f (a 1)] ∉ Q.tuples
        then (1 : ℝ) else 0) ≤ (effectiveRootPinningTolerance q κ : ℝ)) :
    ∃ U : Finset V, U.card ≤ effectiveRootPinningSize q κ ∧ ∃ hc : c ∈ U,
      RootForced A q (Q.induce U) ⟨c, hc⟩ := by
  classical
  let κR : ℝ := κ
  have hκR : 0 < κR := Rat.cast_pos.mpr hκ
  have hκoneR : κR ≤ 1 := by
    dsimp only [κR]
    exact_mod_cast hκone
  let T := rootPinningDenominator κ
  let m := rootPinningSampleSize q T
  obtain ⟨hT, hξle⟩ := rootPinningDenominator_bounds hκ
  obtain ⟨hm, hζ, hcollision, hfailure⟩ := rootPinningBudget q hT
  change 3 ≤ m at hm
  have hξ : 0 < 1 / (T : ℝ) := div_pos zero_lt_one (Nat.cast_pos.mpr (by omega))
  have hσ : κR / 8 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith only [hκoneR]⟩
  have hdeg := CoordinateDegreeAtLeast.oneRoot_pin_gain P hν hκR hκoneR hα hdata
  obtain ⟨a, ha, hmix⟩ := exists_joint_oneRoot_sample (q := q) P Q f c hν hσ
    ((by decide : 2 ≤ 3).trans hm) hdeg hξ.le hζ.le hcollision hbad hfailure
  let B (j : Fin (q + 1)) : Palette 3 (Fin m) :=
    sampledRainbow (P.rootExtension 1) (fun x => a (j, x))
  have hB (j : Fin (q + 1)) : ¬ Deficient A (B j) := by
    intro hdef
    have hprob := isProbabilityWeight_uniformFinWeight (show 0 < m by omega)
    obtain ⟨s, x, _, hx⟩ := exists_conditionalDegree_le_capacity (B j) (by decide) hprob
    have hupper := hx.trans ((coordinateDegreeCapacity_le_deficientCoordinateCapacity hdef).trans hcap)
    have hlower := ha j s x
    change α + κR ^ 2 / 16 - 1 / (T : ℝ) <
      conditionalDegree (B j) (uniformFinWeight m) s x at hlower
    linarith only [hupper, hlower, hξle]
  let into (j : Fin (q + 1)) : Hom (B j) Q :=
    oneRootSampleHom P Q f c (fun x => a (j, x)) (by
      intro s x y hxy d e hd he
      exact hmix s (j, x) (j, y) (fun h => hxy (congrArg Prod.snd h)) d e hd he)
  apply exists_bounded_root_forcing_of_cross_admissions A Q c B hB into
  intro j l hjl x y hx hy
  have hdata_slot (j : Fin (q + 1)) (x : Fin m) (hne : into j x ≠ c) :
      ∃ d : D, a (j, x) = Sum.inl d := by
    cases he : a (j, x) with
    | inl d => exact ⟨d, rfl⟩
    | inr r =>
      apply False.elim
      apply hne
      change collapseOneRoot f c (a (j, x)) = c
      rw [he, collapseOneRoot_root]
  obtain ⟨d, hd⟩ := hdata_slot j x hx
  obtain ⟨e, he⟩ := hdata_slot l y hy
  have ht := hmix (0 : Fin 3) (j, x) (l, y)
    (fun h => hjl (congrArg Prod.fst h)) d e hd he
  change ![c, collapseOneRoot f c (a (j, x)), collapseOneRoot f c (a (l, y))] ∈ Q.tuples
  rw [hd, he, collapseOneRoot_data, collapseOneRoot_data]
  have htuple : Fin.insertNth (0 : Fin 3) c ![f d, f e] = ![c, f d, f e] := by
    funext i
    fin_cases i <;> rfl
  simpa only [htuple] using ht

end SingletonTransfer.Palette
