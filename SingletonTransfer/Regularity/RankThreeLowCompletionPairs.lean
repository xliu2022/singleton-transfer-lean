module

public import SingletonTransfer.Regularity.RankThreeReducedDensity
public import SingletonTransfer.Regularity.ProfileSelection
public import SingletonTransfer.Palette.UniformCompletionSections

/-!
# Few input pairs have low reduced completion degree

The summed original-host cherry tests apply to the union of all low-degree
completion lines. Balanced actual polyad sizes convert the shortfall into
a bound for the fraction of bad input pairs.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition Reduced.Sampling

universe u v
variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ} {c q n : ℕ}

attribute [local instance] Classical.propDecidable

/-- Only a small fraction of the actual pairs of input labels can have
completion degree below the stated threshold. -/
theorem BalancedProfiles.pairFacePartition_low_completion_card
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c) (j : Fin c)
    {σ ε τ d κ β ζ : ℝ} (hb : BalancedProfiles P σ) (hσ : 0 ≤ σ)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (hζ : 0 < ζ) (e : Face 3 I) (i : Fin 3)
    (hdense : ∀ B : Finset (Fin 2 → Fin (a 2)),
      let A := Finset.univ.filter fun p : Fin 3 → Fin (a 2) => Palette.completionInputs i p ∈ B
      let FP := P.pairFacePartition ha2 hsurj
      d * ((FP.selectProfiles e Finset.univ A).card : ℝ) - κ * (n : ℝ) ^ 3 ≤
        (FP.selectProfiles e (labelCell (f e) j) A).card)
    (hbad : ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
      (FaceTest q e) ε).card : ℝ) ≤ β * (n : ℝ) ^ 3) :
    let FP := P.pairFacePartition ha2 hsurj
    let R := FP.regularReduced (fun _ => Finset.univ)
      (fun X => labelCell (f X) j) (fun X _ => FaceTest q X) ε τ
    let C : Palette 3 (Fin (a 2)) := ⟨R.tuples e⟩
    ((Finset.univ.filter fun b =>
      Palette.uniformCompletionDegree C i b <
        (d - τ) * (1 - σ) / (1 + σ) - ζ).card : ℝ) ≤
      ((κ + β) / ζ) * (a 2 : ℝ) ^ 2 := by
  let FP := P.pairFacePartition ha2 hsurj
  let regular := FP.PolyadRegular e Finset.univ (labelCell (f e) j)
    (fun _ => FaceTest q e) ε
  let C : Palette 3 (Fin (a 2)) :=
    ⟨FP.denseProfiles e Finset.univ (labelCell (f e) j) regular τ⟩
  let D : ℝ := (d - τ) * (1 - σ) / (1 + σ) - ζ
  let B := Finset.univ.filter fun b =>
    Palette.uniformCompletionDegree C i b < D
  let A := Finset.univ.filter fun p : Fin 3 → Fin (a 2) => Palette.completionInputs i p ∈ B
  let volume : ℝ := (n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3
  have hvolume : 0 < volume := div_pos
    (pow_pos (Nat.cast_pos.mpr hn) _) (pow_pos (Nat.cast_pos.mpr ha2) _)
  have hM : (0 : ℝ) < a 2 := Nat.cast_pos.mpr ha2
  have hone : 0 < 1 + σ := by linarith
  have htotal : volume * (a 2 : ℝ) * (a 2 : ℝ) ^ 2 = (n : ℝ) ^ 3 := by
    dsimp only [volume]
    field_simp
  have hcountA : (A.card : ℝ) = (a 2 : ℝ) * (B.card : ℝ) := by
    exact_mod_cast Palette.card_full_completion_union i B
  have hcells := hb.pairFacePartition_cell_bounds P ha1 ha2 hsurj hsize e
  have hlower : (1 - σ) * volume * ((a 2 : ℝ) * (B.card : ℝ)) ≤
      ((FP.selectProfiles e Finset.univ A).card : ℝ) := by
    have h := (FP.selectProfiles_card_bounds e Finset.univ A hcells).1
    rwa [hcountA] at h
  have hirreg : FP.irregularMass e (FP.selectProfiles e Finset.univ A) regular ≤
      β * (n : ℝ) ^ 3 :=
    (FP.irregularMass_selectProfiles_le e Finset.univ A regular).trans
      ((pairFacePartition_irregularMass_le P ha1 ha2 hsurj f j ε e).trans hbad)
  have hupper : ∀ p : FP.Profile e,
      ((FP.cellEdges e (FP.selectProfiles e Finset.univ A) p).card : ℝ) ≤
        (1 + σ) * volume := by
    intro p
    exact (Nat.cast_le.mpr (FP.card_cellEdges_mono e
      (FP.selectProfiles_subset e Finset.univ A) p)).trans (hcells p).2
  have hraw := FP.denseProfiles_card_lower e
    (FP.selectProfiles_mono e (Finset.subset_univ _) A) regular hτ hupper (hdense B)
  rw [FP.denseProfiles_selectProfiles] at hraw
  simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hraw
  have hrows := C.card_completion_union_le i B
    (fun b hb => (Finset.mem_filter.mp hb).2.le) ha2
  have hrows' : (1 + σ) * volume *
      ((C.tuples.filter fun p => Palette.completionInputs i p ∈ B).card : ℝ) ≤
        (1 + σ) * volume * (D * (a 2 : ℝ) * (B.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hrows (mul_nonneg hone.le hvolume.le)
  have hscaled := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hdτ)
  have hgap : (d - τ) * (1 - σ) - (1 + σ) * D = (1 + σ) * ζ := by
    dsimp only [D]
    field_simp
    ring
  have hmass : ((d - τ) * (1 - σ) - (1 + σ) * D) *
      (volume * (a 2 : ℝ) * (B.card : ℝ)) ≤ (κ + β) * (n : ℝ) ^ 3 := by
    change (d - τ) * ((FP.selectProfiles e Finset.univ A).card : ℝ) -
      κ * (n : ℝ) ^ 3 - FP.irregularMass e (FP.selectProfiles e Finset.univ A) regular ≤
      (1 + σ) * volume * ((C.tuples.filter fun p => Palette.completionInputs i p ∈ B).card : ℝ) at hraw
    nlinarith [hraw, hrows', hscaled, hirreg]
  rw [hgap] at hmass
  have hplain : ζ * (B.card : ℝ) ≤ (κ + β) * (a 2 : ℝ) ^ 2 := by
    apply (mul_le_mul_iff_right₀ (mul_pos hvolume hM)).mp
    calc
      (volume * (a 2 : ℝ)) * (ζ * (B.card : ℝ)) ≤
          (1 + σ) * ζ * (volume * (a 2 : ℝ) * (B.card : ℝ)) := by
        have hp : 0 ≤ σ * ζ * (volume * (a 2 : ℝ) * (B.card : ℝ)) := by positivity
        nlinarith only [hp]
      _ ≤ (κ + β) * (n : ℝ) ^ 3 := hmass
      _ = (volume * (a 2 : ℝ)) * ((κ + β) * (a 2 : ℝ) ^ 2) := by
        rw [← htotal]
        ring
  change (B.card : ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
  simpa only [mul_comm ζ] using hplain

end SingletonTransfer.Regularity.ComplexPartition
