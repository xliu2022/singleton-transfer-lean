module

public import SingletonTransfer.Palette.SelectorGeometry
public import SingletonTransfer.Weighted.SetSections
public import SingletonTransfer.Weighted.ProductIndependentSets

/-!
# Root fibers and bad lines in the selector

The kernels live on finite probability spaces `X i`, while a line ranges over
all source colors `V i`. Keeping these types separate retains colors of weight
zero in the bad-line argument. Tuple completion turns repeated target roots
into zero entries of the relevant product kernel.
-/

@[expose] public section

namespace SingletonTransfer.WeightedKernel

open Palette

universe u v w x y

variable {ι : Type u} [Fintype ι] [DecidableEq ι]
variable {X : ι → Type v} [∀ i, Fintype (X i)]
variable {V : ι → Type w}
variable {U : ι → Type x} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
variable {W : Type y} {k : ℕ}
variable {E : ∀ i, Palette k (U i)} {T : Palette k W}

/-- The product map on the probability spaces. -/
def selectorMap (f : ∀ i, V i → U i) (g : ∀ i, X i → V i)
    (φ : Hom (pi E) T) (x : ∀ i, X i) : W :=
  φ (fun i => f i (g i (x i)))

noncomputable def selectorFiber (f : ∀ i, V i → U i) (g : ∀ i, X i → V i)
    (φ : Hom (pi E) T) (z : W) : Finset (∀ i, X i) := by
  classical
  exact Finset.univ.filter fun x => selectorMap f g φ x = z

@[simp] theorem mem_selectorFiber (f : ∀ i, V i → U i) (g : ∀ i, X i → V i)
    (φ : Hom (pi E) T) (z : W) (x : ∀ i, X i) :
    x ∈ selectorFiber f g φ z ↔ selectorMap f g φ x = z := by
  classical
  simp [selectorFiber]

/-- A full source-color line through a cofactor point of the probability space. -/
def selectorLine (f : ∀ i, V i → U i) (g : ∀ i, X i → V i)
    (φ : Hom (pi E) T) (j : ι) (a : V j) (w : ∀ i : {i // i ≠ j}, X i) : W :=
  φ (fun i => f i ((Equiv.piSplitAt j V).symm (a, fun l => g l (w l)) i))

omit [∀ i, Fintype (X i)] in
@[simp] theorem selectorLine_support (f : ∀ i, V i → U i)
    (g : ∀ i, X i → V i) (φ : Hom (pi E) T) (j : ι) (a : X j)
    (w : ∀ i : {i // i ≠ j}, X i) :
    selectorLine f g φ j (g j a) w =
      selectorMap f g φ ((Equiv.piSplitAt j X).symm (a, w)) := by
  unfold selectorLine selectorMap
  congr 1
  funext i
  by_cases hi : i = j
  · subst i
    simp [Equiv.piSplitAt]
  · simp [Equiv.piSplitAt, hi]

/-- Cofactor points whose full source-color line repeats the given target color. -/
noncomputable def selectorBadLines (f : ∀ i, V i → U i) (g : ∀ i, X i → V i)
    (φ : Hom (pi E) T) (j : ι) (z : W) : Finset (∀ i : {i // i ≠ j}, X i) := by
  classical
  exact Finset.univ.filter fun w => ∃ a b : V j, a ≠ b ∧
    selectorLine f g φ j a w = z ∧ selectorLine f g φ j b w = z

@[simp] theorem mem_selectorBadLines (f : ∀ i, V i → U i)
    (g : ∀ i, X i → V i) (φ : Hom (pi E) T) (j : ι) (z : W)
    (w : ∀ i : {i // i ≠ j}, X i) :
    w ∈ selectorBadLines f g φ j z ↔ ∃ a b : V j, a ≠ b ∧
      selectorLine f g φ j a w = z ∧ selectorLine f g φ j b w = z := by
  classical
  simp [selectorBadLines]

variable (f : ∀ i, V i → U i) (g : ∀ i, X i → V i) (φ : Hom (pi E) T)
variable {K : ∀ i, X i → X i → ℝ}
variable (hsupport : ∀ i, Supported
  (fun x y => Compatible (E i) (f i (g i x)) (f i (g i y))) (K i))
variable {R : Finset W} (hR : NoRepeatedRoots T R) {z : W} (hz : z ∈ R)

include hsupport hR hz

/-- Every root fiber is independent for the product kernel. -/
theorem selectorFiber_independent (hk : 2 ≤ k) :
    ∀ x ∈ selectorFiber f g φ z, ∀ y ∈ selectorFiber f g φ z,
      piKernel K x y = 0 := by
  intro x hx y hy
  have hx' := (mem_selectorFiber f g φ z x).mp hx
  have hy' := (mem_selectorFiber f g φ z y).mp hy
  apply piKernel_supported hsupport x y
  intro hcompat
  have hroot : φ (fun i => f i (g i (x i))) ∈ R := by
    change selectorMap f g φ x ∈ R
    simpa only [hx'] using hz
  exact root_ne_of_compatible φ hR hk hcompat hroot (hx'.trans hy'.symm)

omit [∀ i, Fintype (X i)] in
/-- Different colors on two lines with a common target root force a zero
cofactor-kernel entry. -/
theorem selectorLine_crossIndependent (j : ι) (hpair : CoversPairs (E j) (f j))
    {a b : V j} (hab : a ≠ b) {w v : ∀ i : {i // i ≠ j}, X i}
    (hw : selectorLine f g φ j a w = z) (hv : selectorLine f g φ j b v = z) :
    piKernel (fun i : {i // i ≠ j} => K i) w v = 0 := by
  apply piKernel_supported (fun i : {i // i ≠ j} => hsupport i) w v
  intro hcompat
  have hne := root_ne_of_pair_covered φ hR f j hpair
    (x := (Equiv.piSplitAt j V).symm (a, fun i => g i (w i)))
    (y := (Equiv.piSplitAt j V).symm (b, fun i => g i (v i)))
    (by simpa [Equiv.piSplitAt] using hab)
    (by
      intro i hi
      simpa [Equiv.piSplitAt, hi] using hcompat ⟨i, hi⟩)
    (by
      change selectorLine f g φ j a w ∈ R
      simpa only [hw] using hz)
  exact hne (hw.trans hv.symm)

/-- Distinct support colors have cross-independent sections of a root fiber. -/
theorem selectorSections_crossIndependent (j : ι)
    (hg : Function.Injective (g j)) (hpair : CoversPairs (E j) (f j))
    {a b : X j} (hab : a ≠ b) :
    ∀ w ∈ coordinateSection (selectorFiber f g φ z) j a,
      ∀ v ∈ coordinateSection (selectorFiber f g φ z) j b,
        piKernel (fun i : {i // i ≠ j} => K i) w v = 0 := by
  intro w hw v hv
  apply selectorLine_crossIndependent f g φ hsupport hR hz j hpair
    (fun he => hab (hg he))
  · rw [selectorLine_support]
    exact (mem_selectorFiber f g φ z _).mp
      ((mem_coordinateSection _ j a w).mp hw)
  · rw [selectorLine_support]
    exact (mem_selectorFiber f g φ z _).mp
      ((mem_coordinateSection _ j b v).mp hv)

/-- The bad-line set is independent, with its witnesses drawn from all source
colors rather than only the support. -/
theorem selectorBadLines_independent (j : ι) (hpair : CoversPairs (E j) (f j)) :
    ∀ w ∈ selectorBadLines f g φ j z, ∀ v ∈ selectorBadLines f g φ j z,
      piKernel (fun i : {i // i ≠ j} => K i) w v = 0 := by
  intro w hw v hv
  obtain ⟨a, _, _, ha, _⟩ := (mem_selectorBadLines f g φ j z w).mp hw
  obtain ⟨b, c, hbc, hb, hc⟩ := (mem_selectorBadLines f g φ j z v).mp hv
  by_cases hab : a = b
  · exact selectorLine_crossIndependent f g φ hsupport hR hz j hpair
      (fun he => hbc (hab.symm.trans he)) ha hc
  · exact selectorLine_crossIndependent f g φ hsupport hR hz j hpair hab ha hb

/-- Every root section is cross-independent from the corresponding bad lines:
one repeated occurrence on a bad line differs from the section color. -/
theorem selectorSection_badLines_crossIndependent (j : ι)
    (hpair : CoversPairs (E j) (f j)) (a : X j) :
    ∀ w ∈ coordinateSection (selectorFiber f g φ z) j a,
      ∀ v ∈ selectorBadLines f g φ j z,
        piKernel (fun i : {i // i ≠ j} => K i) w v = 0 := by
  intro w hw v hv
  have ha : selectorLine f g φ j (g j a) w = z := by
    rw [selectorLine_support]
    exact (mem_selectorFiber f g φ z _).mp
      ((mem_coordinateSection _ j a w).mp hw)
  obtain ⟨b, c, hbc, hb, hc⟩ := (mem_selectorBadLines f g φ j z v).mp hv
  by_cases hab : g j a = b
  · exact selectorLine_crossIndependent f g φ hsupport hR hz j hpair
      (fun he => hbc (hab.symm.trans he)) ha hc
  · exact selectorLine_crossIndependent f g φ hsupport hR hz j hpair hab ha hb

section MassBounds

variable {μ : ∀ i, X i → ℝ} {ρ : ℝ}
variable (hμ : ∀ i, IsProbabilityWeight (μ i))
variable (hK : ∀ i, DoublyStochastic (μ i) (K i))
variable (hKpos : ∀ i x y, 0 ≤ K i x y)
variable (hρ : ∀ i, MeanZeroBound (μ i) (K i) ρ)

include hμ hK hKpos hρ

theorem selectorFiber_mass_le (hk : 2 ≤ k) (hρ0 : 0 ≤ ρ) :
    mass (piWeight μ) (selectorFiber f g φ z) ≤ ρ / (1 + ρ) :=
  independent_mass_le_pi hμ hK hKpos hρ hρ0 _
    (selectorFiber_independent f g φ hsupport hR hz hk)

theorem selectorBadLines_mass_le (j : ι) (hpair : CoversPairs (E j) (f j))
    (hρ0 : 0 ≤ ρ) :
    mass (piWeight (fun i : {i // i ≠ j} => μ i)) (selectorBadLines f g φ j z) ≤
      ρ / (1 + ρ) :=
  independent_mass_le_pi (fun i : {i // i ≠ j} => hμ i)
    (fun i => hK i) (fun i => hKpos i) (fun i => hρ i) hρ0 _
    (selectorBadLines_independent f g φ hsupport hR hz j hpair)

theorem selectorSection_mass_le (j : ι) (hg : Function.Injective (g j))
    (hpair : CoversPairs (E j) (f j)) {a b : X j} (hab : a ≠ b)
    (ha : 0 < mass (piWeight (fun i : {i // i ≠ j} => μ i))
      (coordinateSection (selectorFiber f g φ z) j a)) :
    mass (piWeight (fun i : {i // i ≠ j} => μ i))
      (coordinateSection (selectorFiber f g φ z) j b) ≤
      ρ ^ 2 / mass (piWeight (fun i : {i // i ≠ j} => μ i))
        (coordinateSection (selectorFiber f g φ z) j a) :=
  cross_mass_le_pi (fun i : {i // i ≠ j} => hμ i)
    (fun i => hK i) (fun i => hKpos i) (fun i => hρ i) _ _
    (selectorSections_crossIndependent f g φ hsupport hR hz j hg hpair hab) ha

theorem selectorBadLines_mass_le_of_section (j : ι)
    (hpair : CoversPairs (E j) (f j)) (a : X j)
    (ha : 0 < mass (piWeight (fun i : {i // i ≠ j} => μ i))
      (coordinateSection (selectorFiber f g φ z) j a)) :
    mass (piWeight (fun i : {i // i ≠ j} => μ i)) (selectorBadLines f g φ j z) ≤
      ρ ^ 2 / mass (piWeight (fun i : {i // i ≠ j} => μ i))
        (coordinateSection (selectorFiber f g φ z) j a) :=
  cross_mass_le_pi (fun i : {i // i ≠ j} => hμ i)
    (fun i => hK i) (fun i => hKpos i) (fun i => hρ i) _ _
    (selectorSection_badLines_crossIndependent f g φ hsupport hR hz j hpair a) ha

/-- A uniform lower bound for a heavy section gives the selector's error bound
for its bad lines. -/
theorem selectorBadLines_mass_le_of_heavy_section (j : ι)
    (hpair : CoversPairs (E j) (f j)) (a : X j) {M : ℝ} (hM : 0 < M)
    (ha : M ≤ mass (piWeight (fun i : {i // i ≠ j} => μ i))
      (coordinateSection (selectorFiber f g φ z) j a)) :
    mass (piWeight (fun i : {i // i ≠ j} => μ i)) (selectorBadLines f g φ j z) ≤
      ρ ^ 2 / M :=
  (selectorBadLines_mass_le_of_section f g φ hsupport hR hz hμ hK hKpos hρ
    j hpair a (lt_of_lt_of_le hM ha)).trans
      (div_le_div_of_nonneg_left (sq_nonneg ρ) hM ha)

end MassBounds

end SingletonTransfer.WeightedKernel
