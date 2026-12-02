module

public import SingletonTransfer.Palette.RootForcing
public import SingletonTransfer.Palette.AverageCoordinateDegree
public import SingletonTransfer.Theorems.SelectorFibers

/-!
# Actual root fibers over dense, possibly incomplete pair shadows

Two sections of a root fiber are cross-independent whenever their fixed
colors actually cooccur in the corresponding factor. High sections thus
form independent shadow sets, and a heavy anchor controls the fiber mass
outside that whole set. Pair coverage is not assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.WeightedKernel

open scoped BigOperators
open Palette

universe u v w
variable {ι : Type u} [Fintype ι] [DecidableEq ι]
  {X : ι → Type v} [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]
  {W : Type w} {P : ∀ i, Palette 3 (X i)} {T : Palette 3 W}

attribute [local instance] Classical.propDecidable

def productRootFiber (φ : Hom (pi P) T) (z : W) : Finset (∀ i, X i) :=
  Finset.univ.filter fun x => φ x = z

@[simp] theorem mem_productRootFiber (φ : Hom (pi P) T) (z : W) (x : ∀ i, X i) :
    x ∈ productRootFiber φ z ↔ φ x = z := by
  simp only [productRootFiber, Finset.mem_filter, Finset.mem_univ, true_and]

def productRootSectionMass (μ : ∀ i, X i → ℝ) (φ : Hom (pi P) T) (z : W)
    (j : ι) (a : X j) : ℝ :=
  mass (piWeight (fun i : {i // i ≠ j} => μ i)) (coordinateSection (productRootFiber φ z) j a)

def rootSectionSet (μ : ∀ i, X i → ℝ) (φ : Hom (pi P) T) (z : W)
    (j : ι) (r : ℝ) : Finset (X j) :=
  Finset.univ.filter fun a => r < productRootSectionMass μ φ z j a

@[simp] theorem mem_rootSectionSet (μ : ∀ i, X i → ℝ) (φ : Hom (pi P) T)
    (z : W) (j : ι) (r : ℝ) (a : X j) :
    a ∈ rootSectionSet μ φ z j r ↔ r < productRootSectionMass μ φ z j a := by
  simp only [rootSectionSet, Finset.mem_filter, Finset.mem_univ, true_and]

theorem root_ne_of_shadow_coordinate (φ : Hom (pi P) T) {R : Finset W}
    (hR : NoRepeatedRoots T R) (j : ι) {x y : ∀ i, X i}
    (hxy : (P j).Cooccurs (x j) (y j))
    (hcompat : ∀ i, i ≠ j → (P i).Compatible (x i) (y i)) (hx : φ x ∈ R) :
    φ x ≠ φ y := by
  obtain ⟨a, ha, s, t, hst, hs, ht⟩ := hxy
  apply root_ne_of_pair_completions φ hR hst ?_ hx
  intro i
  by_cases hij : i = j
  · subst i
    exact ⟨a, ha, hs, ht⟩
  · exact hcompat i hij s t hst

variable {μ : ∀ i, X i → ℝ} {K : ∀ i, X i → X i → ℝ} {r : ℝ}
variable (hμ : ∀ i, IsProbabilityWeight (μ i))
  (hK : ∀ i, DoublyStochastic (μ i) (K i)) (hKpos : ∀ i x y, 0 ≤ K i x y)
  (hmean : ∀ i, MeanZeroBound (μ i) (K i) r)
  (hsupport : ∀ i, Supported (P i).Compatible (K i))
  (φ : Hom (pi P) T) {R : Finset W} (hR : NoRepeatedRoots T R) {z : W} (hz : z ∈ R)

include hsupport hR hz in
theorem productRootFiber_independent : ∀ x ∈ productRootFiber φ z,
    ∀ y ∈ productRootFiber φ z, piKernel K x y = 0 := by
  intro x hx y hy
  have hx' := (mem_productRootFiber φ z x).mp hx
  have hy' := (mem_productRootFiber φ z y).mp hy
  apply piKernel_supported hsupport
  intro hcompat
  exact root_ne_of_compatible φ hR (by decide) hcompat
    (by simpa only [hx'] using hz) (hx'.trans hy'.symm)

include hsupport hR hz in
/-- Actual adjacency in one factor is sufficient for section separation. -/
theorem productRootSections_crossIndependent (j : ι) {a b : X j}
    (hab : (P j).Cooccurs a b) :
    ∀ x ∈ coordinateSection (productRootFiber φ z) j a,
      ∀ y ∈ coordinateSection (productRootFiber φ z) j b,
        piKernel (fun i : {i // i ≠ j} => K i) x y = 0 := by
  intro x hx y hy
  have hx' := (mem_productRootFiber φ z _).mp ((mem_coordinateSection _ j a x).mp hx)
  have hy' := (mem_productRootFiber φ z _).mp ((mem_coordinateSection _ j b y).mp hy)
  apply piKernel_supported (fun i : {i // i ≠ j} => hsupport i)
  intro hcompat
  have hne := root_ne_of_shadow_coordinate φ hR j
    (x := (Equiv.piSplitAt j X).symm (a, x))
    (y := (Equiv.piSplitAt j X).symm (b, y))
    (by simpa [Equiv.piSplitAt] using hab)
    (by
      intro i hi
      simpa [Equiv.piSplitAt, hi] using hcompat ⟨i, hi⟩)
    (by simpa only [hx'] using hz)
  exact hne (hx'.trans hy'.symm)

include hμ in
theorem productRootSectionMass_nonneg (j : ι) (a : X j) :
    0 ≤ productRootSectionMass μ φ z j a :=
  mass_nonneg (isProbabilityWeight_pi (fun i : {i // i ≠ j} => hμ i)).1 _

include hμ in
theorem productRootSectionMass_le_one (j : ι) (a : X j) :
    productRootSectionMass μ φ z j a ≤ 1 :=
  mass_le_one (isProbabilityWeight_pi (fun i : {i // i ≠ j} => hμ i)) _

include hμ hK hKpos hmean hsupport hR hz in
theorem productRootSectionMass_mul_le (j : ι) {a b : X j} (hab : (P j).Cooccurs a b) :
    productRootSectionMass μ φ z j a * productRootSectionMass μ φ z j b ≤ r ^ 2 := by
  by_cases ha : 0 < productRootSectionMass μ φ z j a
  · have h := cross_mass_le_pi (fun i : {i // i ≠ j} => hμ i)
      (fun i => hK i) (fun i => hKpos i) (fun i => hmean i) _ _
      (productRootSections_crossIndependent hsupport φ hR hz j hab) ha
    have hm := (le_div_iff₀ ha).mp h
    simpa only [productRootSectionMass, mul_comm] using hm
  · have he : productRootSectionMass μ φ z j a = 0 :=
      le_antisymm (le_of_not_gt ha) (productRootSectionMass_nonneg hμ φ j a)
    rw [he, zero_mul]
    exact sq_nonneg r

include hμ hK hKpos hmean hsupport hR hz in
theorem rootSectionSet_independent (hr : 0 ≤ r) (j : ι) :
    ∀ a ∈ rootSectionSet μ φ z j r, ∀ b ∈ rootSectionSet μ φ z j r, ¬ (P j).Cooccurs a b := by
  intro a ha b hb hab
  have hpa := (mem_rootSectionSet μ φ z j r a).mp ha
  have hpb := (mem_rootSectionSet μ φ z j r b).mp hb
  have hprod := productRootSectionMass_mul_le hμ hK hKpos hmean hsupport φ hR hz j hab
  have hdiff := mul_pos (sub_pos.mpr hpa) (sub_pos.mpr hpb)
  nlinarith only [hprod, hdiff, hpa, hpb, hr]

include hμ hK hKpos hmean hsupport hR hz in
theorem productRootSectionMass_le_of_anchor_neighbor (j : ι) {a b : X j}
    {M : ℝ} (hM : 0 < M) (ha : M ≤ productRootSectionMass μ φ z j a)
    (hab : (P j).Cooccurs a b) : productRootSectionMass μ φ z j b ≤ r ^ 2 / M := by
  apply (le_div_iff₀ hM).mpr
  have h := productRootSectionMass_mul_le hμ hK hKpos hmean hsupport φ hR hz j hab
  have hp := productRootSectionMass_nonneg hμ φ (z := z) j b
  nlinarith only [h, ha, hp]

end SingletonTransfer.WeightedKernel
