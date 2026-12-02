module

public import SingletonTransfer.Palette.RootRepairOutsideTests
public import SingletonTransfer.Palette.RootBlockWitnesses

/-!
# Extending repaired labels to the whole original palette

Common root anchors fix the labels of every surviving root color. Those
blocks are independent in the original shadow. Every remaining color is
then either adjacent to all root blocks, or avoids exactly one; the
proved original link tests give bounded witnesses in both cases. One
bounded invalidity witness therefore glues the labels globally.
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

def rootAnchorBaseBound (q p : ℕ) : ℕ := q * p + 3 * q * q

def rootOutsideWitnessBound (q p : ℕ) : ℕ := p + 1 + q * (rootClassWitnessBound q p + 3)

def rootExtensionLocalBound (q p H : ℕ) : ℕ :=
  max (rootAnchorBaseBound q p + 2 * rootClassWitnessBound q p + 3)
    (rootAnchorBaseBound q p + H * rootOutsideWitnessBound q p)

namespace RootRepairCore

variable (C : RootRepairCore A q Q μ a κ ζ e)

def outsideLabels (x : V) : Option (Fin q) :=
  if h : ∃ i, C.AvoidsRoot x i then some h.choose else none

theorem outsideLabels_eq_of_avoids (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdeg : Q.CoordinateDegreeAtLeast μ (phi q 3 a)) (x : V) (i : Fin q)
    (hi : C.AvoidsRoot x i) : C.outsideLabels x = some i := by
  have he : ∃ j, C.AvoidsRoot x j := ⟨i, hi⟩
  rw [outsideLabels, dite_eq_left he]
  exact congrArg some (C.avoidsRoot_unique hμ hpos hdeg x he.choose_spec hi)

theorem exists_avoids_of_outsideLabels_ne_none (x : V) (h : C.outsideLabels x ≠ none) :
    ∃ i, C.AvoidsRoot x i := by
  by_contra hn
  exact h (by simp only [outsideLabels, hn, dite_false])

variable [∀ i, Fintype (W i)]

/-- Every hypothesis is an actual finite object or an already proved
bounded pinning test. The latter is discharged in the final uniform
local-to-global theorem. -/
theorem valid_outsideLabels_of_bounded_pinning
    (hA : ∀ i, (A i).tuples.Nonempty) {H : ℕ} (hH3 : 3 ≤ H)
    (hH : ∀ i, Fintype.card (W i) ≤ H) (hQ : Q.Rainbow)
    (hμ : IsProbabilityWeight μ) (hpos : ∀ x, 0 < μ x)
    (hdeg : Q.CoordinateDegreeAtLeast μ (phi q 3 a))
    (he : 0 ≤ e) (hbudget : ((q : ℝ) + 1) * e < 1) {p M : ℕ}
    (hpin : ∀ x : V,
      (∀ s : Fin 3, mean (piWeight (fun _ : Fin 2 => C.dataWeight))
        (fun z => if Fin.insertNth s x ![C.dataInto (z 0), C.dataInto (z 1)] ∉ Q.tuples
          then (1 : ℝ) else 0) ≤ ζ) →
      ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x)
    (hM : rootExtensionLocalBound q p H ≤ M)
    (hlocal : LocallyRootLabelled A Q q M) :
    ValidRootLabelling A Q C.outsideLabels := by
  classical
  have hrootpin (i : Fin q) (x : V) (hx : x ∈ C.rootColors i) :
      ∃ U : Finset V, U.card ≤ p ∧ x ∈ U ∧ RootForcedOn A q Q U x :=
    hpin x (C.root_missing_data_le hμ hpos i x hx)
  have hqbudget : (q : ℝ) * e < 1 := by nlinarith only [hbudget, he]
  obtain ⟨anchor, hanchor, hcross⟩ := exists_pairwise_shadow_transversal Q hμ.1 C.rootColors
    C.rootColors_pos he hqbudget (C.cross_nonneighbor_mass_le hμ hpos)
  obtain ⟨R, hRa, hRb⟩ := exists_root_anchor_system A Q anchor
    (fun i => hrootpin i (anchor i) (hanchor i)) hcross
  have hRA (i : Fin q) : R.anchor i ∈ C.rootColors i := by rw [hRa]; exact hanchor i
  have hclass (i : Fin q) (x : V) (hx : x ∈ C.rootColors i) :
      ∃ S : Finset V, S.card ≤ rootClassWitnessBound q p ∧ x ∈ S ∧ R.Fixes S x (some i) :=
    R.exists_block_witness hμ.1 C.rootColors C.rootColors_pos hRA he hbudget
      (C.cross_nonneighbor_mass_le hμ hpos) hrootpin i x hx
  have hind : ∀ i, ∀ x ∈ C.rootColors i, ∀ y ∈ C.rootColors i, ¬ Q.Cooccurs x y := by
    intro i x hx y hy
    obtain ⟨S, hSc, _, hS⟩ := hclass i x hx
    obtain ⟨T, hTc, _, hT⟩ := hclass i y hy
    exact R.not_cooccurs_of_same_witnesses hRb
      ((le_max_left _ _).trans hM) hlocal hSc hTc hS hT
  have hwitness (x : V) : ∃ S : Finset V,
      S.card ≤ rootOutsideWitnessBound q p ∧ x ∈ S ∧ R.Fixes S x (C.outsideLabels x) := by
    apply R.exists_witness_of_neighbors x (C.outsideLabels x)
    · intro hne
      obtain ⟨i, hi⟩ := C.exists_avoids_of_outsideLabels_ne_none x hne
      exact hpin x (C.missing_data_le_of_avoidsRoot hμ hpos hdeg hind x i hi)
    · intro j hlabel
      have hex : ∃ y ∈ C.rootColors j, Q.Cooccurs x y := by
        by_contra! hn
        exact hlabel (C.outsideLabels_eq_of_avoids hμ hpos hdeg x j hn)
      obtain ⟨y, hy, hxy⟩ := hex
      obtain ⟨S, hSc, _, hS⟩ := hclass j y hy
      exact ⟨y, S, hSc, hS, hxy⟩
  exact validRootLabelling_of_bounded_anchor_witnesses A hA hH3 hH Q hQ R.base hRb
    R.anchor R.forced C.outsideLabels hwitness ((le_max_right _ _).trans hM) hlocal

end RootRepairCore
end SingletonTransfer.Palette
