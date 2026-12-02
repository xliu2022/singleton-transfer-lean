module

public import SingletonTransfer.Constructions.RootPinningMixedProbability
public import SingletonTransfer.Palette.RainbowDegreeConcentration
public import SingletonTransfer.Weighted.FiniteAvoidance

/-!
# Joint rainbow samples with every required mixed tuple

The degree events and all cross-sample pair events are bounded in one
actual finite product probability space. The resulting sample supplies
strict degree inequalities and literal allowed tuples simultaneously.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v
variable {D : Type u} {V : Type v} [Fintype D] {q m : ℕ}

attribute [local instance] Classical.propDecidable

theorem exists_joint_oneRoot_sample (P : Palette 3 D) (Q : Palette 3 V)
    (f : D → V) (c : V) {ν : D → ℝ} (hν : IsProbabilityWeight ν)
    {σ d ξ ζ : ℝ} (hσ : σ ∈ Set.Icc (0 : ℝ) 1) (hm : 2 ≤ m)
    (hdeg : (P.rootExtension 1).CoordinateDegreeAtLeast (rootWeight 1 σ ν) d)
    (hξ : 0 ≤ ξ) (hζ : 0 ≤ ζ) (hcollision : 3 / (m : ℝ) ≤ ξ / 2)
    (hbad : ∀ s : Fin 3,
      mean (piWeight (fun _ : Fin 2 => ν))
        (fun z => if Fin.insertNth s c ![f (z 0), f (z 1)] ∉ Q.tuples
          then (1 : ℝ) else 0) ≤ ζ)
    (hfailure : 3 * (q + 1 : ℕ) * (m : ℝ) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) +
      3 * ((q + 1 : ℕ) * (m : ℝ)) ^ 2 * ζ < 1) :
    ∃ z : (Fin (q + 1) × Fin m) → D ⊕ Fin 1,
      (∀ j : Fin (q + 1), ∀ s : Fin 3, ∀ a : Fin m,
        d - ξ < conditionalDegree
          (sampledRainbow (P.rootExtension 1) (fun a => z (j, a)))
            (uniformFinWeight m) s a) ∧
      (∀ s : Fin 3, ∀ a b : Fin (q + 1) × Fin m, a ≠ b → ∀ x y : D,
        z a = Sum.inl x → z b = Sum.inl y →
          Fin.insertNth s c ![f x, f y] ∈ Q.tuples) := by
  classical
  let I := Fin (q + 1) × Fin m
  let w := rootWeight 1 σ ν
  have hw : IsProbabilityWeight w := isProbabilityWeight_rootWeight 1 (by decide) hσ hν
  let degBad (a : Fin (q + 1) × Fin 3 × Fin m) (z : I → D ⊕ Fin 1) : Prop :=
    conditionalDegree (sampledRainbow (P.rootExtension 1) (fun b => z (a.1, b)))
      (uniformFinWeight m) a.2.1 a.2.2 ≤ d - ξ
  let mixBad (a : Fin 3 × I × I) (z : I → D ⊕ Fin 1) : Prop :=
    a.2.1 ≠ a.2.2 ∧ oneRootMixedBad Q f c a.1 (z a.2.1) (z a.2.2)
  have hdegBad (a : Fin (q + 1) × Fin 3 × Fin m) :
      mean (piWeight (fun _ : I => w)) (fun z => if degBad a z then (1 : ℝ) else 0) ≤
        Real.exp (-(m : ℝ) * ξ ^ 2 / 8) := by
    have he := mean_restrict_injective (fun _ : I => w) (fun _ => hw)
      (fun b : Fin m => (a.1, b)) (fun b c h => congrArg Prod.snd h)
      (fun z : Fin m → D ⊕ Fin 1 => if
        conditionalDegree (sampledRainbow (P.rootExtension 1) z)
          (uniformFinWeight m) a.2.1 a.2.2 ≤ d - ξ then (1 : ℝ) else 0)
    change mean (piWeight (fun _ : I => w))
      (fun z => if degBad a z then (1 : ℝ) else 0) = _ at he
    rw [he]
    have h := sampledRainbow_degree_bad_mass (P.rootExtension 1) hw hm hdeg hξ
      hcollision a.2.1 a.2.2
    simpa only [mean, piWeight, mul_ite, mul_one, mul_zero] using h
  have hmixBad (a : Fin 3 × I × I) :
      mean (piWeight (fun _ : I => w)) (fun z => if mixBad a z then (1 : ℝ) else 0) ≤ ζ := by
    by_cases ha : a.2.1 = a.2.2
    · simpa only [mixBad, ha, ne_eq, not_true_eq_false, false_and, ite_false,
        mean_const (isProbabilityWeight_pi (fun _ : I => hw))] using hζ
    · have h := mean_oneRootMixedBad_at_distinct_le Q f c a.1 hν hσ hζ
        (hbad a.1) a.2.1 a.2.2 ha
      simpa only [mixBad, ha, ne_eq, not_false_eq_true, true_and] using h
  have hsum : (Fintype.card (Fin (q + 1) × Fin 3 × Fin m) : ℝ) *
      Real.exp (-(m : ℝ) * ξ ^ 2 / 8) +
      (Fintype.card (Fin 3 × I × I) : ℝ) * ζ < 1 := by
    have he : (Fintype.card (Fin (q + 1) × Fin 3 × Fin m) : ℝ) *
        Real.exp (-(m : ℝ) * ξ ^ 2 / 8) +
        (Fintype.card (Fin 3 × I × I) : ℝ) * ζ =
      3 * (q + 1 : ℕ) * (m : ℝ) * Real.exp (-(m : ℝ) * ξ ^ 2 / 8) +
        3 * ((q + 1 : ℕ) * (m : ℝ)) ^ 2 * ζ := by
      simp only [Fintype.card_prod, Fintype.card_fin, I, Nat.cast_mul, Nat.cast_ofNat]
      ring
    rw [he]
    exact hfailure
  obtain ⟨z, hzdeg, hzmix⟩ := exists_avoid_two_families
    (isProbabilityWeight_pi (fun _ : I => hw)) degBad mixBad hdegBad
    (fun a => by
      convert hmixBad a using 1
      congr 3
      funext z
      exact ite_cond_congr rfl) hsum
  refine ⟨z, ?_, ?_⟩
  · intro j s a
    exact lt_of_not_ge (hzdeg (j, s, a))
  · intro s a b hab x y hx hy
    have hnot := hzmix (s, a, b)
    have hnot' : ¬ (a ≠ b ∧ oneRootMixedBad Q f c s (z a) (z b)) := hnot
    rw [hx, hy] at hnot'
    exact not_not.mp (fun h => hnot' ⟨hab, h⟩)

end SingletonTransfer.Palette
