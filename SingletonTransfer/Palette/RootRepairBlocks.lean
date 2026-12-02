module

public import SingletonTransfer.Palette.RootRepairCore
public import SingletonTransfer.Palette.RootWitnesses
public import SingletonTransfer.Weighted.NormalizedImageMass

/-!
# Actual original color blocks of a stable repaired core

The normalized core labels determine literal subsets of the original
palette. Their masses, data palette, root pinning tests, and shadow
nonneighbor estimates are transported without changing the host.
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

def rootColors (i : Fin q) : Finset V := (rootBlockColors C.labels i).image Subtype.val

def dataColors : Finset V := (rootDataColors C.labels).image Subtype.val

def dataPalette : Palette 3 (rootDataColors C.labels) := C.relation.induce (rootDataColors C.labels)

def dataWeight : rootDataColors C.labels → ℝ :=
  normalizedRestriction (normalizedRestriction μ C.colors) (rootDataColors C.labels)

def dataInto : Hom C.dataPalette Q := C.into.comp (C.relation.induceHom (rootDataColors C.labels))

@[simp] theorem dataInto_apply (x : rootDataColors C.labels) : C.dataInto x = x.val.val := rfl

theorem core_probability (hμ : IsProbabilityWeight μ) :
    IsProbabilityWeight (normalizedRestriction μ C.colors) :=
  isProbabilityWeight_normalizedRestriction hμ.1 C.colors C.retained_pos

theorem core_data_mass_pos (hμ : IsProbabilityWeight μ) :
    0 < mass (normalizedRestriction μ C.colors) (rootDataColors C.labels) := by
  have ht := rootDataMass_add_rootBlockMass (C.core_probability hμ) C.labels
  have hT := C.numeric.2.1
  linarith only [ht, hT]

theorem data_probability (hμ : IsProbabilityWeight μ) : IsProbabilityWeight C.dataWeight :=
  isProbabilityWeight_normalizedRestriction (C.core_probability hμ).1 _ (C.core_data_mass_pos hμ)

theorem retained_mass_eq (hμ : IsProbabilityWeight μ) :
    mass μ C.colors = 1 - mass μ C.colorsᶜ := by
  rw [mass_compl_eq_one_sub hμ]
  ring

theorem rootColors_mass (i : Fin q) :
    mass μ (C.rootColors i) = mass μ C.colors *
      rootBlockMass (normalizedRestriction μ C.colors) C.labels i :=
  mass_image_normalizedRestriction μ C.colors C.retained_pos.ne' _

theorem dataColors_mass (hμ : IsProbabilityWeight μ) :
    mass μ C.dataColors = mass μ C.colors *
      (1 - ∑ i, rootBlockMass (normalizedRestriction μ C.colors) C.labels i) := by
  rw [dataColors, mass_image_normalizedRestriction μ C.colors C.retained_pos.ne']
  congr 1
  linarith only [rootDataMass_add_rootBlockMass (C.core_probability hμ) C.labels]

theorem rootColors_pos (i : Fin q) : 0 < mass μ (C.rootColors i) := by
  rw [C.rootColors_mass]
  exact mul_pos C.retained_pos (C.numeric.2.2.1 i)

theorem dataColors_pos (hμ : IsProbabilityWeight μ) : 0 < mass μ C.dataColors := by
  rw [C.dataColors_mass hμ]
  exact mul_pos C.retained_pos C.numeric.2.1

theorem rootColors_disjoint {i j : Fin q} (hij : i ≠ j) :
    Disjoint (C.rootColors i) (C.rootColors j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hyRoot, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
  have he : z = y := Subtype.ext hzy
  subst z
  exact Finset.disjoint_left.mp (rootBlockColors_disjoint C.labels hij) hyRoot hz

theorem rootColors_disjoint_data (i : Fin q) : Disjoint (C.rootColors i) C.dataColors := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  obtain ⟨y, hyRoot, rfl⟩ := Finset.mem_image.mp hx
  obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp hy
  have he : z = y := Subtype.ext hzy
  subst z
  exact Finset.disjoint_left.mp (rootBlockColors_disjoint_data C.labels i) hyRoot hz

theorem data_degree (hμ : IsProbabilityWeight μ) :
    C.dataPalette.CoordinateDegreeAtLeast C.dataWeight (a - κ ^ 2 / 32) :=
  rootLabel_data_degreeAtLeast C.relation C.labels C.valid.1 (C.core_probability hμ)
    (C.core_data_mass_pos hμ) C.degree C.numeric.2.2.2.1.le

theorem root_missing_data_le (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (i : Fin q) (x : V) (hx : x ∈ C.rootColors i) (s : Fin 3) :
    mean (piWeight (fun _ : Fin 2 => C.dataWeight))
      (fun z => if Fin.insertNth s x ![C.dataInto (z 0), C.dataInto (z 1)] ∉ Q.tuples
        then (1 : ℝ) else 0) ≤ ζ := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hypos : 0 < normalizedRestriction μ C.colors y := div_pos (hpos _) C.retained_pos
  exact rootLabel_missing_data_probability_le C.relation Q C.into C.labels C.valid.1
    (C.core_probability hμ) (C.core_data_mass_pos hμ) C.degree
    ((mem_rootBlockColors C.labels i y).mp hy) hypos (C.numeric.2.2.2.2.1 i).le s

theorem cross_nonneighbor_mass_le (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (i j : Fin q) (hij : i ≠ j) (x : V) (hx : x ∈ C.rootColors i) :
    mass μ ((C.rootColors j).filter fun y => ¬ Q.Cooccurs x y) ≤ e * mass μ (C.rootColors j) := by
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hypos : 0 < normalizedRestriction μ C.colors y := div_pos (hpos _) C.retained_pos
  have hlocal := rootLabel_cross_nonneighbor_mass_le C.relation Q C.into C.labels C.valid.1
    (C.core_probability hμ) (C.core_data_mass_pos hμ) C.degree hij
    ((mem_rootBlockColors C.labels i y).mp hy) hypos (C.numeric.2.2.2.2.2.1 i j).le
  rw [C.rootColors_mass]
  calc
    _ = mass μ (((rootBlockColors C.labels j).filter
        fun z => ¬ Q.Cooccurs y.val z.val).image Subtype.val) := by
      congr 1
      ext z
      simp only [rootColors, Finset.mem_filter, Finset.mem_image]
      constructor
      · rintro ⟨⟨t, ht, rfl⟩, hn⟩
        exact ⟨t, ⟨ht, hn⟩, rfl⟩
      · rintro ⟨t, ⟨ht, hn⟩, rfl⟩
        exact ⟨⟨t, ht, rfl⟩, hn⟩
    _ = mass μ C.colors * mass (normalizedRestriction μ C.colors)
        ((rootBlockColors C.labels j).filter fun z => ¬ Q.Cooccurs y.val z.val) :=
      mass_image_normalizedRestriction μ C.colors C.retained_pos.ne' _
    _ ≤ mass μ C.colors * (e * rootBlockMass (normalizedRestriction μ C.colors) C.labels j) :=
      mul_le_mul_of_nonneg_left hlocal C.retained_pos.le
    _ = _ := by ring

end RootRepairCore
end SingletonTransfer.Palette
