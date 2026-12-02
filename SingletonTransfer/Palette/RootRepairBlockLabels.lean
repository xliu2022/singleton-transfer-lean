module

public import SingletonTransfer.Palette.RootRepairBlocks

/-!
# Extending the repaired block names to the original color type

Only surviving root colors receive a root name at this stage. Original
masses and normalized data tests are computed exactly; no deleted colors
or tuples are silently reintroduced into the repaired relation.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}
variable {A : ∀ i, Palette 3 (W i)} {Q : Palette 3 V} {μ : V → ℝ} {a κ ζ e : ℝ}

attribute [local instance] Classical.propDecidable

namespace RootRepairCore

variable (C : RootRepairCore A q Q μ a κ ζ e)

def labelsOn (x : V) : Option (Fin q) :=
  if hx : x ∈ C.colors then C.labels ⟨x, hx⟩ else none

theorem labelsOn_eq_some_iff (x : V) (i : Fin q) :
    C.labelsOn x = some i ↔ x ∈ C.rootColors i := by
  classical
  constructor
  · intro h
    unfold labelsOn at h
    split at h
    · rename_i hx
      exact Finset.mem_image.mpr ⟨⟨x, hx⟩, (mem_rootBlockColors _ _ _).mpr h, rfl⟩
    · cases h
  · intro h
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp h
    rw [labelsOn, dite_eq_left y.property]
    exact (mem_rootBlockColors _ _ _).mp hy

theorem labelsOn_data (x : V) (hx : x ∈ C.dataColors) : C.labelsOn x = none := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  rw [labelsOn, dite_eq_left y.property]
  exact (mem_rootDataColors _ _).mp hy

theorem rootBlockColors_labelsOn (i : Fin q) : rootBlockColors C.labelsOn i = C.rootColors i := by
  ext x
  exact (mem_rootBlockColors _ _ _).trans (C.labelsOn_eq_some_iff x i)

theorem rootBlockMass_labelsOn (i : Fin q) :
    rootBlockMass μ C.labelsOn i = mass μ (C.rootColors i) := by
  rw [rootBlockMass, C.rootBlockColors_labelsOn]

theorem noRepeatedLabelsOn_of_independent
    (hind : ∀ i, ∀ x ∈ C.rootColors i, ∀ y ∈ C.rootColors i, ¬ Q.Cooccurs x y) :
    NoRepeatedRootLabels Q C.labelsOn := by
  intro t ht j l i hj hl
  by_contra hne
  exact hind i (t j) ((C.labelsOn_eq_some_iff _ _).mp hj)
    (t l) ((C.labelsOn_eq_some_iff _ _).mp hl) ⟨t, ht, j, l, hne, rfl, rfl⟩

theorem sum_dataColors (F : V → ℝ) :
    (∑ x : rootDataColors C.labels, F x.val.val) = ∑ x ∈ C.dataColors, F x := by
  rw [Finset.sum_coe_sort (rootDataColors C.labels) (fun x : C.colors => F x.val)]
  rw [dataColors, Finset.sum_image (by intro x _ y _ h; exact Subtype.ext h)]

theorem dataWeight_eq_original (x : rootDataColors C.labels) :
    C.dataWeight x = μ x.val.val / mass μ C.dataColors := by
  have he := mass_image_normalizedRestriction μ C.colors C.retained_pos.ne' (rootDataColors C.labels)
  change mass μ C.dataColors = mass μ C.colors *
    mass (normalizedRestriction μ C.colors) (rootDataColors C.labels) at he
  rw [he]
  unfold dataWeight normalizedRestriction
  ring

/-- The nested data restriction has exactly the original data-square
mass, so root pinning tests concern the literal original palette. -/
theorem data_pair_mean_mul_mass_sq (hμ : IsProbabilityWeight μ) (F : V → V → ℝ) :
    mass μ C.dataColors ^ 2 * mean (piWeight (fun _ : Fin 2 => C.dataWeight))
      (fun x => F (C.dataInto (x 0)) (C.dataInto (x 1))) =
      ∑ x ∈ C.dataColors, ∑ y ∈ C.dataColors, μ x * μ y * F x y := by
  rw [mean_fin_two_pair _ (fun x y => F (C.dataInto x) (C.dataInto y))]
  have hsum : (∑ x : rootDataColors C.labels, ∑ y : rootDataColors C.labels,
      μ x.val.val * μ y.val.val * F x.val.val y.val.val) =
      ∑ x ∈ C.dataColors, ∑ y ∈ C.dataColors, μ x * μ y * F x y := by
    rw [C.sum_dataColors (fun x => ∑ y : rootDataColors C.labels, μ x * μ y.val.val * F x y.val.val)]
    apply Finset.sum_congr rfl
    intro x _
    exact C.sum_dataColors (fun y => μ x * μ y * F x y)
  rw [← hsum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [C.dataWeight_eq_original x, C.dataWeight_eq_original y]
  simp only [dataInto_apply]
  field_simp [(C.dataColors_pos hμ).ne']

end RootRepairCore
end SingletonTransfer.Palette
