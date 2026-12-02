module

public import SingletonTransfer.Palette.RootPatternCounts
public import SingletonTransfer.Weighted.QuotientCounts

/-!
# All labelled root-pattern maps are controlled by injective invalid images

Every actual map factors through an enumeration of its image. The quotient
map is onto, and invalidity passes to the image palette by the genuine
label-preserving map. Finite weighted quotient counting then gives an
explicit constant independent of the host alphabet and all atom weights.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w} {s H q : ℕ}

attribute [local instance] Classical.propDecidable

omit [Fintype V] in
/-- An actual finite map factors onto its image and then injectively into
the host, including maps with repeated values and the empty map. -/
theorem exists_fin_image_factorization (f : Fin s → V) :
    ∃ r : ℕ, r ≤ s ∧ ∃ u : Fin s → Fin r, Function.Surjective u ∧
      ∃ g : Fin r → V, Function.Injective g ∧ g ∘ u = f := by
  let S : Finset V := Finset.univ.image f
  let e := Fintype.equivFin S
  let u : Fin s → Fin (Fintype.card S) := fun i =>
    e ⟨f i, Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  let g : Fin (Fintype.card S) → V := fun j => (e.symm j).val
  have hcard : Fintype.card S ≤ s := by
    rw [Fintype.card_coe]
    exact Finset.card_image_le.trans_eq (by simp)
  have hu : Function.Surjective u := by
    intro j
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (e.symm j).property
    refine ⟨i, ?_⟩
    apply e.symm.injective
    change e.symm (e ⟨f i, _⟩) = e.symm j
    rw [Equiv.symm_apply_apply]
    exact Subtype.ext hi
  have hg : Function.Injective g := Subtype.val_injective.comp e.symm.injective
  refine ⟨Fintype.card S, hcard, u, hu, g, hg, ?_⟩
  funext i
  exact congrArg Subtype.val (e.symm_apply_apply ⟨f i,
    Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩)

/-- The full weighted labelled homomorphism count is bounded by the
injective invalid-image count, with the uniform finite factor `(H+1)^H`. -/
theorem labelledHomDensity_le_quotient_rootInvalidMass
    (A : ∀ i, Palette 3 (W i)) (P : Palette 3 (Fin s))
    (ℓ : Fin s → Option (Fin q)) (hP : ¬ ValidRootLabelling A P ℓ)
    (hs : s ≤ H) (Q : Palette 3 V) (ρ : V → Option (Fin q))
    {μ : V → ℝ} (hμ : IsProbabilityWeight μ) :
    labelledHomDensity P ℓ Q ρ μ ≤ (((H + 1) ^ H : ℕ) : ℝ) *
      rootInvalidMass A Q ρ μ H := by
  apply mass_le_bounded_quotient_sum hμ hs (labelledHomCopies P ℓ Q ρ)
    (fun r => rootInvalidTuples A Q ρ r.val)
  intro f hf
  have hmap := (mem_labelledHomCopies P ℓ Q ρ f).mp hf
  obtain ⟨r, hr, u, hu, g, hg, hfg⟩ := exists_fin_image_factorization f
  let R : Fin (H + 1) := ⟨r, Nat.lt_succ_iff.mpr (hr.trans hs)⟩
  let lift : Hom P (Q.clone g) := {
    toFun := u
    map_tuple := by
      intro t ht
      apply mem_clone.mpr
      simpa only [← Function.comp_assoc, hfg] using hmap.1 t ht }
  have hlabels : ∀ i, (ρ ∘ g) (lift i) = ℓ i := by
    intro i
    change ρ (g (u i)) = ℓ i
    rw [show g (u i) = f i from congrFun hfg i]
    exact hmap.2 i
  have hbad : ¬ ValidRootLabelling A (Q.clone g) (ρ ∘ g) :=
    not_validRootLabelling_of_hom lift hP hlabels
  exact ⟨R, u, hu, g, (mem_rootInvalidTuples A Q ρ r g).mpr ⟨hg, hbad⟩, hfg⟩

end SingletonTransfer.Palette
