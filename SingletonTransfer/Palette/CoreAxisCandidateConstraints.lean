module

public import SingletonTransfer.Palette.CoreAxisCrossThresholds
public import SingletonTransfer.Palette.CoreMixedTuples
public import SingletonTransfer.Weighted.LinearUniqueLabels

/-! # A prescribed core neighborhood forbids two common regular candidates -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling InjectionChannel
open scoped BigOperators

universe u v w z

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Nonempty (A i)]
  {m : ℕ} {C : ∀ i, ProperFace (m + 2) (A i) → Type z}
  [∀ i J, Nonempty (C i J)]
  {κ : Type*} {V : κ → Type*} {R : Type*} [Fintype R] [DecidableEq R]
  {P : ∀ i, CoreFacePalette (m + 1) (B i) (A i) (C i)}
  {F : ∀ a, KGraph (m + 2) (V a)} {χ : TypeSpace B A → Option R}

def regularCandidates (χ : TypeSpace B A → Option R) (j : I) (L : Finset R) (ell : ℝ)
    (b : B j) : Finset R := L.filter fun l => ell < rootMass χ j l (Sum.inl b)

theorem Admissible.common_candidate_labels_card_le_one (hχ : Admissible P F χ)
    {r ε ell : ℝ} (hr : 0 < r) (hr3 : r ≤ 1 / 3) (hε : 0 ≤ ε)
    (hP : ∀ i, (P i).aux.support.HasMinCodegree ((1 - r) * Fintype.card (A i)))
    (hm : ∀ i, m < Fintype.card (A i))
    (herr : ∀ d ≤ m, ∀ i, error (Fin d) (A i) ≤ ε)
    (hell : 0 < ell) (hcross : 36 * r ^ 2 < ell * (3 / 4))
    (hbudget : (m : ℝ) * ε + 4 * ε ^ 2 / ell + 4 * ε ^ 2 / (3 / 4) < ell ^ m)
    (j : I) (L : Finset R) (D : R → Finset (A j))
    (hD : ∀ l ∈ L, 9 * r / 10 < mass (uniformWeight (A j)) (D l))
    (hhigh : ∀ l ∈ L, ∀ a ∈ D l, 3 / 4 ≤ rootMass χ j l (Sum.inr a))
    (hdisj : ∀ l l', l ≠ l' → Disjoint (D l) (D l'))
    (U : Face (m + 1) (B j))
    (hlink : (1 - r) * Fintype.card (A j) ≤ ((P j).links U).card) :
    (commonLabels (regularCandidates χ j L ell) U.val).card ≤ 1 := by
  classical
  let u := KGraph.enumerate U.val U.property
  have hu : KGraph.tupleEdge u = U.val := KGraph.tupleEdge_enumerate U.val U.property
  have humem (d : Fin (m + 1)) : u d ∈ U.val :=
    hu ▸ KGraph.mem_tupleEdge.mpr ⟨d, rfl⟩
  let K := commonLabels (regularCandidates χ j L ell) U.val
  have hL (l : R) (hl : l ∈ K) : l ∈ L :=
    (mem_filter.mp ((mem_filter.mp hl).2 (u 0) (humem 0))).1
  have hcore (l : R) (hl : l ∈ K) (d : Fin (m + 1)) :
      ell < rootMass χ j l (Sum.inl (u d)) :=
    (mem_filter.mp ((mem_filter.mp hl).2 (u d) (humem d))).2
  have hmiss (l : R) (hl : l ∈ K) : D l ⊆ ((P j).links U)ᶜ := by
    intro a ha
    apply mem_compl.mpr
    intro haU
    let p₀ : FacePalette.Profile (C j) := fun J => Classical.choice inferInstance
    have ht : KGraph.tupleEdge (CoreFacePalette.mixedTuple u a) ∈ ((P j).profileGraph p₀).edges := by
      rw [CoreFacePalette.tupleEdge_mixedTuple, hu]
      exact (P j).mixed_edge p₀ U haU
    exact hχ.root_sections_forbid_of_bounds hr hr3 hε hP hm herr hell.le hell
      (by norm_num : (0 : ℝ) < 3 / 4) hcross hbudget j l
      (CoreFacePalette.mixedTuple u a)
      (by simpa only [CoreFacePalette.mixedTuple_zero] using (hcore l hl 0).le)
      (by simpa only [CoreFacePalette.mixedTuple_one] using hhigh l (hL l hl) a ha)
      (fun d => by simpa only [CoreFacePalette.mixedTuple_succ_succ] using (hcore l hl d.succ).le)
      p₀ ht
  have hmissing : mass (uniformWeight (A j)) ((P j).links U)ᶜ ≤ r := by
    rw [mass_compl_eq_one_sub isProbabilityWeight_uniformWeight]
    have hmassing : mass (uniformWeight (A j)) ((P j).links U) =
        (((P j).links U).card : ℝ) / (Fintype.card (A j) : ℝ) := by
      simp only [mass, uniformWeight, sum_const, nsmul_eq_mul, mul_one_div]
    rw [hmassing]
    have hd := (le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr hlink
    linarith only [hd]
  apply card_le_one.mpr
  intro l hl l' hl'
  by_contra hne
  have hsub : D l ∪ D l' ⊆ ((P j).links U)ᶜ := union_subset (hmiss l hl) (hmiss l' hl')
  have hb := (mass_mono isProbabilityWeight_uniformWeight.1 hsub).trans hmissing
  have he : mass (uniformWeight (A j)) (D l ∪ D l') =
      mass (uniformWeight (A j)) (D l) + mass (uniformWeight (A j)) (D l') :=
    sum_union (hdisj l l' hne)
  rw [he] at hb
  linarith only [hb, hD l (hL l hl), hD l' (hL l' hl'), hr]

end SingletonTransfer.CoreAxis
