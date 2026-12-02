module

public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.CoordinateCardinality
public import SingletonTransfer.Weighted.BoxMean

/-! # Deleting finitely many actual coordinate hyperplanes -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open Finset Reduced.Sampling
open scoped BigOperators

universe u v

variable {I : Type u} {X : Type v} [Fintype I] [DecidableEq I]
  [Fintype X] [DecidableEq X] [Nonempty X]

def pinSlice (p : I × X) : Finset (I → X) :=
  univ.filter (fun x => x p.1 = p.2)

def pinSliceUnion (B : Finset (I × X)) : Finset (I → X) := B.biUnion pinSlice

def deletePins (U : Finset (I → X)) (B : Finset (I × X)) : Finset (I → X) :=
  U \ pinSliceUnion B

omit [Nonempty X] in
@[simp] theorem mem_pinSlice (p : I × X) (x : I → X) : x ∈ pinSlice p ↔ x p.1 = p.2 := by
  simp only [pinSlice, mem_filter, mem_univ, true_and]

theorem mass_pinSlice (p : I × X) :
    mass (piWeight (fun _ : I => uniformWeight X)) (pinSlice p) = 1 / Fintype.card X := by
  rw [← mean_indicator]
  have he : indicator (pinSlice p) = fun x => if x p.1 = p.2 then 1 else 0 := by
    funext x
    simp only [indicator, mem_pinSlice]
  rw [he, mean_coordinate_lift (μ := fun _ : I => uniformWeight X)
    (fun _ => isProbabilityWeight_uniformWeight) p.1 (fun z : X => if z = p.2 then 1 else 0)]
  simp [mean, uniformWeight]

theorem mass_pinSliceUnion_le (B : Finset (I × X)) :
    mass (piWeight (fun _ : I => uniformWeight X)) (pinSliceUnion B) ≤
      (B.card : ℝ) / Fintype.card X := by
  have h := mass_biUnion_le (isProbabilityWeight_pi
    (fun _ : I => isProbabilityWeight_uniformWeight)).1 B pinSlice
  simpa only [pinSliceUnion, mass_pinSlice, sum_const, nsmul_eq_mul, mul_one_div] using h

theorem mass_deletePins_lower (U : Finset (I → X)) (B : Finset (I × X)) :
    mass (piWeight (fun _ : I => uniformWeight X)) U - (B.card : ℝ) / Fintype.card X ≤
      mass (piWeight (fun _ : I => uniformWeight X)) (deletePins U B) := by
  have hpoint (x : I → X) : indicator U x ≤
      indicator (deletePins U B) x + indicator (pinSliceUnion B) x := by
    unfold indicator
    simp only [deletePins, mem_sdiff]
    split_ifs <;> simp_all
  have h := mean_mono (isProbabilityWeight_pi
    (fun _ : I => isProbabilityWeight_uniformWeight)).1 hpoint
  rw [mean_add, mean_indicator, mean_indicator, mean_indicator] at h
  linarith only [h, mass_pinSliceUnion_le B]

theorem section_deletePins_zero (U : Finset (I → X)) (B : Finset (I × X))
    (p : I × X) (hp : p ∈ B) :
    coordinateMean (fun _ : I => uniformWeight X) (indicator (deletePins U B)) p.1 p.2 = 0 := by
  have he : (fun x : I → X => indicator (deletePins U B) (Function.update x p.1 p.2)) =
      fun _ => 0 := by
    funext x
    have hslice : Function.update x p.1 p.2 ∈ pinSliceUnion B := by
      apply mem_biUnion.mpr
      exact ⟨p, hp, (mem_pinSlice p _).mpr (Function.update_self _ _ _)⟩
    exact ite_eq_right (fun hx => (mem_sdiff.mp hx).2 hslice)
  change mean _ (fun x => indicator (deletePins U B) (Function.update x p.1 p.2)) = 0
  rw [he, mean_const (isProbabilityWeight_pi (fun _ : I => isProbabilityWeight_uniformWeight))]

theorem section_deletePins_le (U : Finset (I → X)) (B : Finset (I × X)) (p : I × X) :
    coordinateMean (fun _ : I => uniformWeight X) (indicator (deletePins U B)) p.1 p.2 ≤
      coordinateMean (fun _ : I => uniformWeight X) (indicator U) p.1 p.2 := by
  apply mean_mono (isProbabilityWeight_pi (fun _ : I => isProbabilityWeight_uniformWeight)).1
  intro x
  unfold indicator
  have hsub : deletePins U B ⊆ U := sdiff_subset
  by_cases hx : Function.update x p.1 p.2 ∈ deletePins U B
  · simp only [ite_eq_left hx, ite_eq_left (hsub hx), le_refl]
  · rw [ite_eq_right hx]
    split_ifs <;> norm_num

theorem exists_heavy_pins_of_remainders (U : Finset (I → X)) (k : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hrem : ∀ B : Finset (I × X), B.card < k → ∃ p : I × X,
      τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator (deletePins U B)) p.1 p.2) :
    ∃ pins : Fin k ↪ I × X, ∀ j,
      τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator U) (pins j).1 (pins j).2 := by
  classical
  let H : Finset (I × X) := univ.filter (fun p =>
    τ ≤ coordinateMean (fun _ : I => uniformWeight X) (indicator U) p.1 p.2)
  have hcard : k ≤ H.card := by
    by_contra hn
    obtain ⟨p, hp⟩ := hrem H (Nat.lt_of_not_ge hn)
    have hpH : p ∈ H := mem_filter.mpr ⟨mem_univ _, hp.trans (section_deletePins_le U H p)⟩
    rw [section_deletePins_zero U H p hpH] at hp
    exact (not_le_of_gt hτ) hp
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le
    (show Fintype.card (Fin k) ≤ Fintype.card H by simpa only [Fintype.card_fin, Fintype.card_coe] using hcard)
  refine ⟨e.trans ⟨Subtype.val, Subtype.val_injective⟩, ?_⟩
  intro j
  exact (mem_filter.mp (e j).property).2

end SingletonTransfer.WeightedKernel
