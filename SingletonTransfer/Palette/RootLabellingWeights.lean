module

public import SingletonTransfer.Palette.RootLabellingPullback
public import SingletonTransfer.Palette.CoordinateClassCapacity
public import SingletonTransfer.Constructions.RootMassBounds
public import SingletonTransfer.Weighted.SetSections

/-!
# Actual color-block weights of a root labelling

Pushing a color weight along the canonical root-labelling homomorphism
keeps each data atom and aggregates exactly each labelled root block.
The scalar root-mass inequalities therefore apply to the original labelled
palette, with its actual block masses.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u v w
variable {q : ℕ} {V : Type u} [Fintype V] {ι : Type v} {W : ι → Type w}

attribute [local instance] Classical.propDecidable

def rootBlockColors (ρ : V → Option (Fin q)) (r : Fin q) : Finset V :=
  Finset.univ.filter fun x => ρ x = some r

@[simp] theorem mem_rootBlockColors (ρ : V → Option (Fin q)) (r : Fin q) (x : V) :
    x ∈ rootBlockColors ρ r ↔ ρ x = some r := by
  simp only [rootBlockColors, Finset.mem_filter, Finset.mem_univ, true_and]

def rootBlockMass (μ : V → ℝ) (ρ : V → Option (Fin q)) (r : Fin q) : ℝ :=
  mass μ (rootBlockColors ρ r)

theorem rootLabellingMap_eq_inl_iff (ρ : V → Option (Fin q)) (x : V)
    (y : rootDataColors ρ) : rootLabellingMap ρ x = Sum.inl y ↔ x = y.val := by
  constructor
  · intro h
    unfold rootLabellingMap at h
    split at h
    · exact congrArg Subtype.val (Sum.inl.inj h)
    · cases h
  · intro h
    subst x
    exact rootLabellingMap_data ρ y

theorem pushWeight_rootLabellingMap_data (ρ : V → Option (Fin q)) (μ : V → ℝ)
    (x : rootDataColors ρ) :
    pushWeight (rootLabellingMap ρ) μ (Sum.inl x) = μ x.val := by
  classical
  simp only [pushWeight, rootLabellingMap_eq_inl_iff, Finset.sum_filter,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]

theorem pushWeight_rootLabellingMap_root (ρ : V → Option (Fin q)) (μ : V → ℝ)
    (r : Fin q) :
    pushWeight (rootLabellingMap ρ) μ (Sum.inr r) = rootBlockMass μ ρ r := by
  simp only [pushWeight, rootLabellingMap_eq_inr_iff, rootBlockMass, mass, rootBlockColors]

theorem rootBlockMass_nonneg {μ : V → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (ρ : V → Option (Fin q)) (r : Fin q) : 0 ≤ rootBlockMass μ ρ r :=
  mass_nonneg hμ _

theorem rootBlockMass_le_one {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (ρ : V → Option (Fin q)) (r : Fin q) : rootBlockMass μ ρ r ≤ 1 :=
  mass_le_one hμ _

theorem rootDataMass_add_rootBlockMass {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (ρ : V → Option (Fin q)) :
    mass μ (rootDataColors ρ) + ∑ r, rootBlockMass μ ρ r = 1 := by
  have h := (hμ.pushWeight (rootLabellingMap ρ)).2
  rw [Fintype.sum_sum_type] at h
  simp_rw [pushWeight_rootLabellingMap_data, pushWeight_rootLabellingMap_root] at h
  rw [Finset.sum_coe_sort] at h
  exact h

theorem sum_rootBlockMass_mem_Icc {μ : V → ℝ} (hμ : IsProbabilityWeight μ)
    (ρ : V → Option (Fin q)) : (∑ r, rootBlockMass μ ρ r) ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨Finset.sum_nonneg (fun r _ => rootBlockMass_nonneg hμ.1 ρ r), ?_⟩
  have ht := rootDataMass_add_rootBlockMass hμ ρ
  have hd := mass_nonneg hμ.1 (rootDataColors ρ)
  linarith only [ht, hd]

theorem rootBlockColors_disjoint (ρ : V → Option (Fin q)) {i j : Fin q}
    (hij : i ≠ j) : Disjoint (rootBlockColors ρ i) (rootBlockColors ρ j) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  exact hij (Option.some.inj ((mem_rootBlockColors ρ i x).mp hx |>.symm.trans
    ((mem_rootBlockColors ρ j x).mp hy)))

theorem rootBlockColors_disjoint_data (ρ : V → Option (Fin q)) (i : Fin q) :
    Disjoint (rootBlockColors ρ i) (rootDataColors ρ) := by
  apply Finset.disjoint_left.mpr
  intro x hx hy
  have h := (mem_rootBlockColors ρ i x).mp hx
  rw [(mem_rootDataColors ρ x).mp hy] at h
  cases h

/-- Every labelled near-optimal palette satisfies the actual scalar
feasibility constraints, including the unbalanced root-square term. -/
theorem ValidRootLabelling.mass_bounds {A : ∀ i, Palette 3 (W i)}
    {P : Palette 3 V} {ρ : V → Option (Fin q)} (hρ : ValidRootLabelling A P ρ)
    (hq : 5 ≤ q) {μ : V → ℝ} (hμ : IsProbabilityWeight μ) {d a : ℝ}
    (hdeg : P.CoordinateDegreeAtLeast μ d) (ha : deficientCoordinateCapacity A ≤ a) :
    d ≤ ternaryRootDegree q (∑ r, rootBlockMass μ ρ r) ∧
      d ≤ 1 - (∑ r, rootBlockMass μ ρ r ^ 2) -
        (1 - a) * (1 - ∑ r, rootBlockMass μ ρ r) ^ 2 := by
  let D := P.induce (rootDataColors ρ)
  have hprob := hμ.pushWeight (rootLabellingMap ρ)
  have hpush : (D.rootExtension q).CoordinateDegreeAtLeast
      (pushWeight (rootLabellingMap ρ) μ) d :=
    CoordinateDegreeAtLeast.pushWeight (rootLabellingHom P ρ hρ.1) hμ hdeg
  have hcap : coordinateDegreeCapacity D ≤ a :=
    (coordinateDegreeCapacity_le_deficientCoordinateCapacity hρ.2).trans ha
  have h := CoordinateDegreeAtLeast.rootExtension_mass_bounds D hq hprob hpush hcap
  simpa only [pushWeight_rootLabellingMap_root] using h

end SingletonTransfer.Palette
