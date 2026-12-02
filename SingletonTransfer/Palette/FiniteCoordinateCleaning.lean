module

public import SingletonTransfer.Palette.CoordinateRestriction

/-!
# One common color restriction cleans a finite family of constituents

Delete the union of all low-degree colors, over every constituent and every
coordinate. This is an actual common injected subalphabet; its size and all
surviving coordinate degrees satisfy the displayed bounds.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open Reduced.Sampling

universe u
variable {J : Type u} [Fintype J] {M : ℕ}

attribute [local instance] Classical.propDecidable

theorem exists_common_coordinate_cleaning (C : J → Palette 3 (Fin M))
    (hM : 0 < M) {D α ρ : ℝ}
    (hbad : ∀ j i, ((Finset.univ.filter fun a =>
      conditionalDegree (C j) (uniformWeight (Fin M)) i a < D).card : ℝ) ≤ α * M)
    (hρ : 3 * (Fintype.card J : ℝ) * α ≤ ρ) (hρone : ρ < 1) :
    ∃ s : ℕ, 0 < s ∧ ∃ σ : Fin s ↪ Fin M,
      (M : ℝ) - (s : ℝ) ≤ ρ * M ∧
      ∀ j, ((C j).clone σ).CoordinateDegreeAtLeast (uniformWeight (Fin s)) (D - 3 * ρ) := by
  let badAt (p : J × Fin 3) := Finset.univ.filter fun a =>
    conditionalDegree (C p.1) (uniformWeight (Fin M)) p.2 a < D
  let bad : Finset (Fin M) := Finset.univ.biUnion badAt
  have hbadcard : (bad.card : ℝ) ≤ ρ * M := by
    have hcard : (bad.card : ℝ) ≤ ∑ p : J × Fin 3, ((badAt p).card : ℝ) := by
      exact_mod_cast (Finset.card_biUnion_le (s := Finset.univ) (t := badAt))
    have hsum := Finset.sum_le_sum (s := (Finset.univ : Finset (J × Fin 3)))
      (fun p _ => hbad p.1 p.2)
    have he : (∑ _p : J × Fin 3, α * (M : ℝ)) =
        (3 * (Fintype.card J : ℝ) * α) * (M : ℝ) := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
      ring
    exact hcard.trans (hsum.trans (he.trans_le
      (mul_le_mul_of_nonneg_right hρ (Nat.cast_nonneg M))))
  let kept : Finset (Fin M) := Finset.univ \ bad
  have hsum : kept.card + bad.card = M := by
    simpa only [kept, Finset.card_univ, Fintype.card_fin] using
      Finset.card_sdiff_add_card_eq_card (Finset.subset_univ bad)
  have hsumReal : (kept.card : ℝ) + (bad.card : ℝ) = M := by exact_mod_cast hsum
  have hMreal : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hsmall : (bad.card : ℝ) < M :=
    hbadcard.trans_lt (by nlinarith only [hMreal, hρone])
  have hkept : 0 < kept.card := by
    have hz : (0 : ℝ) < kept.card := by linarith only [hsumReal, hsmall]
    exact_mod_cast hz
  let σ : Fin kept.card ↪ Fin M := (kept.orderEmbOfFin rfl).toEmbedding
  have hsize : (M : ℝ) - (kept.card : ℝ) ≤ ρ * M := by
    linarith only [hsumReal, hbadcard]
  refine ⟨kept.card, hkept, σ, hsize, ?_⟩
  intro j
  apply (C j).coordinateDegreeAtLeast_uniform_clone hM hkept σ hsize
  intro i a
  apply le_of_not_gt
  intro hlow
  have hmem : σ a ∈ kept := kept.orderEmbOfFin_mem rfl a
  have hnot : σ a ∉ bad := (Finset.mem_sdiff.mp hmem).2
  apply hnot
  apply Finset.mem_biUnion.mpr
  refine ⟨(j, i), Finset.mem_univ _, ?_⟩
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlow⟩

end SingletonTransfer.Palette
