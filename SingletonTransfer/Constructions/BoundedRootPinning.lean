module

public import SingletonTransfer.Constructions.RootPinningGain
public import SingletonTransfer.Constructions.RootPinningJointSampling
public import SingletonTransfer.Constructions.RootPinningSampleSize
public import SingletonTransfer.Palette.BoundedRootForcing
public import SingletonTransfer.Palette.CoordinateClassCapacity

/-!
# A bounded actual witness forcing a color to be a root

The bound and pair tolerance are selected before the ambient palettes,
their weights, and the deficient capacity. A formal-root sample gives
`q+1` genuine non-deficient admissions. All cross tuples are retained in
one induced palette of the promised bounded size.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w z
variable {ι : Type w} {W : ι → Type z}

attribute [local instance] Classical.propDecidable

/-- The bound is uniform in the source and target color alphabets and in
the value of the deficient capacity. Zero-weight data colors are allowed. -/
theorem exists_bounded_root_pinning (A : ∀ i, Palette 3 (W i)) (q : ℕ)
    {κ : ℝ} (hκ : 0 < κ) (hκone : κ ≤ 1) :
    ∃ p : ℕ, 0 < p ∧ ∃ ζ : ℝ, 0 < ζ ∧
      ∀ (D : Type u) (V : Type v) [Fintype D] [Fintype V]
        (P : Palette 3 D) (Q : Palette 3 V) (f : Hom P Q) (c : V)
        (ν : D → ℝ) (α : ℝ),
        deficientCoordinateCapacity A ≤ α → α ≤ 1 - κ →
        IsProbabilityWeight ν →
        P.CoordinateDegreeAtLeast ν (α - κ ^ 2 / 32) →
        (∀ s : Fin 3, mean (piWeight (fun _ : Fin 2 => ν))
          (fun a => if Fin.insertNth s c ![f (a 0), f (a 1)] ∉ Q.tuples
            then (1 : ℝ) else 0) ≤ ζ) →
        ∃ U : Finset V, U.card ≤ p ∧ ∃ hc : c ∈ U,
          RootForced A q (Q.induce U) ⟨c, hc⟩ := by
  have hξ : 0 < κ ^ 2 / 16 := by positivity
  obtain ⟨m, hm, ζ, hζ, hcollision, hfailure⟩ := exists_root_pinning_budget q hξ
  refine ⟨1 + (q + 1) * m, by omega, ζ, hζ, ?_⟩
  intro D V _ _ P Q f c ν α hcap hα hν hdata hbad
  have hσ : κ / 8 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨by positivity, by linarith only [hκone]⟩
  have hdeg := CoordinateDegreeAtLeast.oneRoot_pin_gain P hν hκ hκone hα hdata
  obtain ⟨a, ha, hmix⟩ := exists_joint_oneRoot_sample (q := q) P Q f c hν hσ
    (by omega) hdeg hξ.le hζ.le hcollision hbad hfailure
  let B (j : Fin (q + 1)) : Palette 3 (Fin m) :=
    sampledRainbow (P.rootExtension 1) (fun x => a (j, x))
  have hB (j : Fin (q + 1)) : ¬ Deficient A (B j) := by
    intro hdef
    have hprob := isProbabilityWeight_uniformFinWeight (show 0 < m by omega)
    obtain ⟨s, x, _, hx⟩ := exists_conditionalDegree_le_capacity (B j) (by decide) hprob
    have hupper := hx.trans ((coordinateDegreeCapacity_le_deficientCoordinateCapacity hdef).trans hcap)
    have hlower := ha j s x
    change α + κ ^ 2 / 16 - κ ^ 2 / 16 <
      conditionalDegree (B j) (uniformFinWeight m) s x at hlower
    linarith only [hupper, hlower]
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
