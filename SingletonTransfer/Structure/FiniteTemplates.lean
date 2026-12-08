module

public import SingletonTransfer.Structure.WeightedProfiles
public import SingletonTransfer.Structure.EditHomDensity
public import SingletonTransfer.Palette.SharpCollision
public import SingletonTransfer.Structure.ExtremalProfiles

/-!
# Finite weighted templates with repeated class indices

A template is a symmetric finite zero-one relation and a strictly positive
probability vector.  No rainbow restriction is imposed on its classes.
Finite realizations enforce distinct actual vertices only after pulling
back the relation along a vertex-to-class map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Palette WeightedKernel Filter
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

/-- The finite weighted templates of Definition 5.1, including repeated indices. -/
structure FiniteWeightedTemplate (k : ℕ) where
  classCount : ℕ
  palette : Palette k (Fin classCount)
  symmetric : palette.Symmetric
  weight : Fin classCount → ℝ
  positive : ∀ i, 0 < weight i
  sum_one : ∑ i, weight i = 1

namespace FiniteWeightedTemplate

variable {k : ℕ}

theorem probability (T : FiniteWeightedTemplate k) : IsProbabilityWeight T.weight :=
  ⟨fun i => (T.positive i).le, T.sum_one⟩

theorem classCount_pos (T : FiniteWeightedTemplate k) : 0 < T.classCount := by
  by_contra h
  have hc : T.classCount = 0 := by omega
  have hs := T.sum_one
  have hempty : IsEmpty (Fin T.classCount) := by rw [hc]; infer_instance
  let := hempty
  simp at hs

def profile (T : FiniteWeightedTemplate k) : HomProfile k :=
  weightedHomProfile T.palette T.weight T.probability

/-- Realization with a specified class assignment; repeated class indices
remain permitted, while repeated actual vertices are removed. -/
def realize {n : ℕ} (T : FiniteWeightedTemplate k) (label : Fin n → Fin T.classCount) :
    KGraph k (Fin n) :=
  (T.palette.clone label).rainbowPart.toKGraph (rainbowPart_rainbow _)

theorem realize_toPalette {n : ℕ} (T : FiniteWeightedTemplate k)
    (label : Fin n → Fin T.classCount) :
    (T.realize label).toPalette = (T.palette.clone label).rainbowPart :=
  toKGraph_toPalette _ (T.symmetric.clone label |>.rainbowPart)

/-- The only discrepancy from the weighted template comes from collisions
among actual sampled vertices. The bound uses the number of source vertices. -/
theorem homDensity_realize_bounds {n : ℕ} (T : FiniteWeightedTemplate k)
    (label : Fin n → Fin T.classCount) (hn : 0 < n) (A : FiniteGraph k) :
    0 ≤ homDensity A.2.toPalette T.palette (pushWeight label (uniformFinWeight n)) -
      finiteHomDensity A (T.realize label) ∧
    homDensity A.2.toPalette T.palette (pushWeight label (uniformFinWeight n)) -
      finiteHomDensity A (T.realize label) ≤ (A.1.choose 2 : ℝ) / n := by
  let P := T.palette.clone label
  let bad : Finset (Fin A.1 → Fin n) := Finset.univ.filter (fun f => ¬ Function.Injective f)
  have hμ := isProbabilityWeight_uniformFinWeight hn
  have hnonneg := (isProbabilityWeight_pi (fun _ : Fin A.1 => hμ)).1
  have hsub : homFunctions A.2.toPalette P ⊆ homFunctions A.2.toPalette P.rainbowPart ∪ bad := by
    intro f hf
    by_cases hi : Function.Injective f
    · apply Finset.mem_union_left
      apply mem_homFunctions.mpr
      intro t ht
      exact mem_rainbowPart.mpr ⟨mem_homFunctions.mp hf t ht,
        hi.comp (A.2.toPalette_rainbow t ht)⟩
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩)
  have hm := (mass_mono hnonneg hsub).trans
    (mass_union_le hnonneg (homFunctions A.2.toPalette P.rainbowPart) bad)
  have hb : mass (piWeight (fun _ : Fin A.1 => uniformFinWeight n)) bad ≤
      (A.1.choose 2 : ℝ) / n := mass_noninjective_uniform_samples_le A.1 n hn
  have hmono : homDensity A.2.toPalette P.rainbowPart (uniformFinWeight n) ≤
      homDensity A.2.toPalette P (uniformFinWeight n) :=
    homDensity_mono A.2.toPalette (fun t ht => (mem_rainbowPart.mp ht).1) hμ.1
  change homDensity A.2.toPalette P (uniformFinWeight n) ≤
    homDensity A.2.toPalette P.rainbowPart (uniformFinWeight n) +
      mass (piWeight (fun _ : Fin A.1 => uniformFinWeight n)) bad at hm
  rw [← homDensity_clone]
  simp only [finiteHomDensity, realize_toPalette]
  change 0 ≤ homDensity A.2.toPalette P (uniformFinWeight n) -
      homDensity A.2.toPalette P.rainbowPart (uniformFinWeight n) ∧ _
  constructor <;> linarith only [hm, hb, hmono]

/-- Every realization whose class proportions converge has the true
weighted homomorphism profile, for every finite test simultaneously. -/
theorem tendsto_finiteHomDensity_realize
    (T : FiniteWeightedTemplate k) {n : ℕ → ℕ} (hn : Tendsto n atTop atTop)
    (label : (j : ℕ) → Fin (n j) → Fin T.classCount)
    (hweight : ∀ i, Tendsto (fun j => pushWeight (label j) (uniformFinWeight (n j)) i)
      atTop (nhds (T.weight i))) (A : FiniteGraph k) :
    Tendsto (fun j => finiteHomDensity A (T.realize (label j))) atTop
      (nhds ((T.profile A : Set.Icc (0 : ℝ) 1) : ℝ)) := by
  have hw : Tendsto (fun j => pushWeight (label j) (uniformFinWeight (n j)))
      atTop (nhds T.weight) := tendsto_pi_nhds.mpr hweight
  have hp := (continuous_homDensity A.2.toPalette T.palette).tendsto T.weight |>.comp hw
  have hd : Tendsto (fun j =>
      homDensity A.2.toPalette T.palette (pushWeight (label j) (uniformFinWeight (n j))) -
        finiteHomDensity A (T.realize (label j))) atTop (nhds 0) := by
    have he : ∀ᶠ j in atTop,
        0 ≤ homDensity A.2.toPalette T.palette (pushWeight (label j) (uniformFinWeight (n j))) -
          finiteHomDensity A (T.realize (label j)) ∧
        homDensity A.2.toPalette T.palette (pushWeight (label j) (uniformFinWeight (n j))) -
          finiteHomDensity A (T.realize (label j)) ≤ (A.1.choose 2 : ℝ) / n j := by
      filter_upwards [hn.eventually (eventually_ge_atTop 1)] with j hj
      exact T.homDensity_realize_bounds (label j) (by omega) A
    exact squeeze_zero' (he.mono fun _ h => h.1) (he.mono fun _ h => h.2)
      ((tendsto_const_div_atTop_nhds_zero_nat (A.1.choose 2 : ℝ)).comp hn)
  simpa only [Function.comp_apply, sub_sub_cancel, sub_zero, profile, weightedHomProfile] using hp.sub hd

end FiniteWeightedTemplate
end SingletonTransfer.Structure
