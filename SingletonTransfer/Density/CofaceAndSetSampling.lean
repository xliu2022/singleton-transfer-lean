module

public import SingletonTransfer.Density.CofaceSetWeights

/-! # One actual class sample preserving coface weights and fixed neighborhoods -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.SamplingProbability

open Finset TestSystem FacePrefixAveraging
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {J : Type v} [Fintype J]

theorem exists_coface_and_set_sample
    (f₀ : Fin k) (w : Finset I → ℝ) (hw : ∀ X, w X ∈ Set.Icc (0 : ℝ) 1)
    (b : Face k I → ℝ) (hb : ∀ E, 0 ≤ b E) (sets : J → Finset I)
    (m : ℕ) {a ε β γ : ℝ}
    (ha : a ≤ 1) (hε : 0 < ε) (hεone : ε ≤ 1) (hβ : 0 ≤ β) (hγ : 0 < γ)
    (hkm : k ≤ m) (hm : 4 * ((k - 1 : ℕ) + 1 : ℝ) / ε ≤ m)
    (hbad : (∑ E, b E) ≤ β * Fintype.card (Face k I))
    (hgood : ∀ x : OtherPositions f₀ → I, Function.Injective x → prefixMean b f₀ x ≤ γ →
      a ≤ finiteMean (fun v => w (insert v (KGraph.prefixEdge f₀ x))))
    (hsets : ∀ j, a * Fintype.card I ≤ ((sets j).card : ℝ))
    (hbudget : (m : ℝ) ^ 2 / Fintype.card I +
      ((Fintype.card J : ℝ) + 1) * (m : ℝ) ^ (k - 1) *
        (β / γ + Real.exp (-ε ^ 2 * (m : ℝ) / 2)) < 1) :
    ∃ g : Fin m ↪ I,
      (∀ U : Finset (Fin m), U.card + 1 = k →
        (a - ε) * m ≤ ∑ v ∈ univ \ U, w (insert (g v) (U.image g))) ∧
      ∀ j, (a - ε) * m ≤ ((univ.filter fun v : Fin m => g v ∈ sets j).card : ℝ) := by
  classical
  obtain ⟨g, hg⟩ := exists_raw_coface_set_sample f₀ w hw b hb sets m
    ha hε hεone hβ hγ hm hbad hgood hsets hbudget
  refine ⟨g, ?_, ?_⟩
  · intro U hU
    let enum : OtherPositions f₀ ≃ U := Fintype.equivOfCardEq (by
      rw [card_otherPositions, Fintype.card_coe]
      omega)
    let e : OtherPositions f₀ ↪ Fin m :=
      ⟨fun i => (enum i).val, Subtype.val_injective.comp enum.injective⟩
    have himage : (univ : Finset (OtherPositions f₀)).image e = U := by
      ext v
      simp only [mem_image, mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact (enum i).property
      · intro hv
        exact ⟨enum.symm ⟨v, hv⟩, congrArg Subtype.val (enum.apply_symm_apply ⟨v, hv⟩)⟩
    have hprefix : KGraph.prefixEdge f₀ (g ∘ e) = U.image g := by
      change univ.image (g ∘ e) = U.image g
      rw [← image_image, himage]
    have hinj : Function.Injective (g ∘ e) := g.injective.comp e.injective
    have hrange (v : Fin m) : v ∈ univ \ U ↔ v ∉ Set.range e := by
      rw [← himage]
      simp only [mem_sdiff, mem_univ, true_and, mem_image, Set.mem_range]
    have hsum : (∑ v : Remaining e, w (insert (g v.val) (U.image g))) =
        ∑ v ∈ univ \ U, w (insert (g v) (U.image g)) :=
      (sum_subtype (univ \ U) hrange (fun v => w (insert (g v) (U.image g)))).symm
    have h := hg none e
    change (a - ε) * m ≤ ∑ v : Remaining e,
      if Function.Injective (g ∘ e) then w (insert (g v.val) (KGraph.prefixEdge f₀ (g ∘ e))) else 1 at h
    simpa only [hinj, ite_true, hprefix, hsum] using h
  · intro j
    let e : OtherPositions f₀ ↪ Fin m :=
      (Function.Embedding.subtype (fun i : Fin k => i ≠ f₀)).trans (Fin.castLEEmb hkm)
    have h := hg (some j) e
    have he : outsideWeight e g (cofaceSetWeights f₀ w sets (some j)) =
        ((univ.filter fun v : Remaining e => g v.val ∈ sets j).card : ℝ) := by
      simp only [outsideWeight, cofaceSetWeights]
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [he] at h
    exact h.trans (Nat.cast_le.mpr (remaining_count_le e g (fun v => v ∈ sets j)))

end SingletonTransfer.SamplingProbability
