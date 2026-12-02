module

public import SingletonTransfer.Regularity.RankThreeReducedDensity
public import SingletonTransfer.Regularity.ProfileSelection
public import SingletonTransfer.Palette.UniformCoordinateSections

/-!
# Few pair labels have low reduced coordinate degree

The host test is applied to the union of all low-degree pair-label cells.
Balanced actual polyad sizes then convert its shortfall into a bound for
the fraction of such labels. The error is independent of the alphabet size.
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

/-- Uniformly over all original pair labels, only a small fraction can
fall below the stated reduced coordinate degree. -/
theorem BalancedProfiles.pairFacePartition_low_degree_card
    (P : Labeling V 2 a) (ha1 : a 1 = 1) (ha2 : 0 < a 2)
    (hsurj : ∀ e : Face 2 I, Function.Surjective (P.topLabel e))
    (f : ∀ e : Face 3 I, LocalVertices V e.val → Fin c) (j : Fin c)
    {σ ε τ d κ β ζ : ℝ} (hb : BalancedProfiles P σ) (hσ : 0 ≤ σ)
    (hn : 0 < n) (hsize : ∀ i, Fintype.card (V i) = n)
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (hζ : 0 < ζ) (e : Face 3 I) (i : Fin 3)
    (hdense : ∀ B : Finset (Fin (a 2)),
      let A := Finset.univ.filter fun p : Fin 3 → Fin (a 2) => p i ∈ B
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
      Palette.conditionalDegree C (uniformWeight (Fin (a 2))) i b <
        (d - τ) * (1 - σ) / (1 + σ) - ζ).card : ℝ) ≤
      ((κ + β) / ζ) * (a 2 : ℝ) := by
  let FP := P.pairFacePartition ha2 hsurj
  let regular := FP.PolyadRegular e Finset.univ (labelCell (f e) j)
    (fun _ => FaceTest q e) ε
  let C : Palette 3 (Fin (a 2)) :=
    ⟨FP.denseProfiles e Finset.univ (labelCell (f e) j) regular τ⟩
  let D : ℝ := (d - τ) * (1 - σ) / (1 + σ) - ζ
  let B := Finset.univ.filter fun b =>
    Palette.conditionalDegree C (uniformWeight (Fin (a 2))) i b < D
  let A := Finset.univ.filter fun p : Fin 3 → Fin (a 2) => p i ∈ B
  let volume : ℝ := (n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3
  have hvolume : 0 < volume := div_pos
    (pow_pos (Nat.cast_pos.mpr hn) _) (pow_pos (Nat.cast_pos.mpr ha2) _)
  have hM : (0 : ℝ) < a 2 := Nat.cast_pos.mpr ha2
  have hM2 : (0 : ℝ) < (a 2 : ℝ) ^ 2 := pow_pos hM _
  have hone : 0 < 1 + σ := by linarith
  have htotal : volume * (a 2 : ℝ) ^ 2 * (a 2 : ℝ) = (n : ℝ) ^ 3 := by
    dsimp only [volume]
    field_simp
  have hcountA : (A.card : ℝ) = (a 2 : ℝ) ^ 2 * (B.card : ℝ) := by
    exact_mod_cast Palette.card_full_coordinate_union i B
  have hcells := hb.pairFacePartition_cell_bounds P ha1 ha2 hsurj hsize e
  have hlower : (1 - σ) * volume * ((a 2 : ℝ) ^ 2 * (B.card : ℝ)) ≤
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
  have hrows := C.card_coordinate_union_le i B
    (fun b hb => (Finset.mem_filter.mp hb).2.le) ha2
  have hrows' : (1 + σ) * volume *
      ((C.tuples.filter fun p => p i ∈ B).card : ℝ) ≤
        (1 + σ) * volume * (D * (a 2 : ℝ) ^ 2 * (B.card : ℝ)) :=
    mul_le_mul_of_nonneg_left hrows (mul_nonneg hone.le hvolume.le)
  have hscaled := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hdτ)
  have hgap : (d - τ) * (1 - σ) - (1 + σ) * D = (1 + σ) * ζ := by
    dsimp only [D]
    field_simp
    ring
  have hmass : ((d - τ) * (1 - σ) - (1 + σ) * D) *
      (volume * (a 2 : ℝ) ^ 2 * (B.card : ℝ)) ≤ (κ + β) * (n : ℝ) ^ 3 := by
    change (d - τ) * ((FP.selectProfiles e Finset.univ A).card : ℝ) -
      κ * (n : ℝ) ^ 3 - FP.irregularMass e (FP.selectProfiles e Finset.univ A) regular ≤
      (1 + σ) * volume * ((C.tuples.filter fun p => p i ∈ B).card : ℝ) at hraw
    nlinarith [hraw, hrows', hscaled, hirreg]
  rw [hgap] at hmass
  have hplain : ζ * (B.card : ℝ) ≤ (κ + β) * (a 2 : ℝ) := by
    apply (mul_le_mul_iff_right₀ (mul_pos hvolume hM2)).mp
    calc
      (volume * (a 2 : ℝ) ^ 2) * (ζ * (B.card : ℝ)) ≤
          (1 + σ) * ζ * (volume * (a 2 : ℝ) ^ 2 * (B.card : ℝ)) := by
        have hp : 0 ≤ σ * ζ * (volume * (a 2 : ℝ) ^ 2 * (B.card : ℝ)) := by positivity
        nlinarith only [hp]
      _ ≤ (κ + β) * (n : ℝ) ^ 3 := hmass
      _ = (volume * (a 2 : ℝ) ^ 2) * ((κ + β) * (a 2 : ℝ)) := by
        rw [← htotal]
        ring
  change (B.card : ℝ) ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ hζ]
  simpa only [mul_comm ζ] using hplain

end SingletonTransfer.Regularity.ComplexPartition
