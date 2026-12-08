module

public import SingletonTransfer.Structure.AtomicRootSelection

/-! The atom-selection argument for the actual class-plus-residual labels. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V] {q : ℕ}

theorem pushWeight_rootPartitionMap_root (R : Finset V) (e : R ↪ Fin q)
    (x : V → ℝ) (v : R) :
    pushWeight (rootPartitionMap R e) x (Sum.inr (e v)) = x v := by
  have hv : rootPartitionMap R e v = Sum.inr (e v) := by
    simp only [rootPartitionMap, dite_eq_left v.property]
  have he (u : V) : rootPartitionMap R e u = Sum.inr (e v) ↔ u = v := by
    rw [← hv]
    exact (rootPartitionMap_injective R e).eq_iff
  simp only [pushWeight, Finset.sum_filter, he]
  simp

end SingletonTransfer.Palette

namespace SingletonTransfer.Structure

open Palette Filter
open scoped Topology

attribute [local instance] Classical.propDecidable

variable {I : Type*} [DecidableEq I] {q n : ℕ}

abbrev TransversalVertex (S : Finset I) (n : ℕ) := S ⊕ Fin n

/-- The atom occupying a root slot; a residual label or an unused slot gives `none`. -/
def transversalRootAtom (S : Finset I) (R : Finset (TransversalVertex S n))
    (e : R ↪ Fin q) (r : Fin q) : Option I :=
  if h : ∃ i : S, ∃ hv : Sum.inl i ∈ R, e ⟨Sum.inl i, hv⟩ = r then
    some h.choose.val else none

theorem transversalRootAtom_eq_some (S : Finset I) (R : Finset (TransversalVertex S n))
    (e : R ↪ Fin q) (r : Fin q) (i : I) :
    transversalRootAtom S R e r = some i ↔
      ∃ hi : i ∈ S, ∃ hv : Sum.inl (⟨i, hi⟩ : S) ∈ R,
        e ⟨Sum.inl ⟨i, hi⟩, hv⟩ = r := by
  unfold transversalRootAtom
  split_ifs with h
  · obtain ⟨hv, he⟩ := h.choose_spec
    constructor
    · intro hh
      have hi : h.choose.val = i := Option.some.inj hh
      subst i
      exact ⟨h.choose.property, hv, he⟩
    · rintro ⟨hi, hv', he'⟩
      have hvEq := e.injective (he.trans he'.symm)
      have hiEq : h.choose.val = i := by
        have hh := Sum.inl.inj (congrArg Subtype.val hvEq)
        exact congrArg Subtype.val hh
      exact congrArg some hiEq
  · constructor
    · simp
    · rintro ⟨hi, hv, he⟩
      exact (h ⟨⟨i, hi⟩, hv, he⟩).elim

theorem transversalRootAtom_injective (S : Finset I) (R : Finset (TransversalVertex S n))
    (e : R ↪ Fin q) (r s : Fin q) (i : I)
    (hr : transversalRootAtom S R e r = some i)
    (hs : transversalRootAtom S R e s = some i) : r = s := by
  obtain ⟨hi, hv, he⟩ := (transversalRootAtom_eq_some S R e r i).mp hr
  obtain ⟨hi', hv', he'⟩ := (transversalRootAtom_eq_some S R e s i).mp hs
  exact he.symm.trans he'

theorem transversalRootAtom_weight (S : Finset I) (R : Finset (TransversalVertex S n))
    (e : R ↪ Fin q) (x : TransversalVertex S n → ℝ) (a : I → ℝ) (b : ℝ)
    (hx : ∀ i : S, x (Sum.inl i) = a i / b) (r : Fin q) (i : I)
    (hr : transversalRootAtom S R e r = some i) :
    pushWeight (rootPartitionMap R e) x (Sum.inr r) = a i / b := by
  obtain ⟨hi, hv, he⟩ := (transversalRootAtom_eq_some S R e r i).mp hr
  rw [← he, pushWeight_rootPartitionMap_root]
  exact hx ⟨i, hi⟩

theorem transversalRootAtom_residual_bound (S : Finset I)
    (R : Finset (TransversalVertex S n)) (e : R ↪ Fin q)
    (x : TransversalVertex S n → ℝ) {δ : ℝ} (hδ : 0 ≤ δ)
    (hx : ∀ v : Fin n, x (Sum.inr v) ≤ δ) (r : Fin q)
    (hr : transversalRootAtom S R e r = none) :
    pushWeight (rootPartitionMap R e) x (Sum.inr r) ≤ δ := by
  by_cases he : r ∈ Set.range e
  · obtain ⟨v, rfl⟩ := he
    rw [pushWeight_rootPartitionMap_root]
    cases hcase : v.val with
    | inl i =>
        have hmem : Sum.inl i ∈ R := hcase ▸ v.property
        have hsome : transversalRootAtom S R e (e v) = some i.val := by
          apply (transversalRootAtom_eq_some S R e (e v) i.val).mpr
          exact ⟨i.property, hmem, congrArg e (Subtype.ext hcase.symm)⟩
        rw [hsome] at hr
        cases hr
    | inr u => simpa only [hcase] using hx u
  · rw [pushWeight_rootPartitionMap_unused_root R e x r he]
    exact hδ

/-- Class representatives in the actual varying samples are forced into
the roots as soon as their persistent weights dominate all data weights. -/
theorem eventually_transversal_atom_captured
    (S : ℕ → Finset I) (N : ℕ → ℕ)
    (R : (j : ℕ) → Finset (TransversalVertex (S j) (N j)))
    (e : (j : ℕ) → R j ↪ Fin q)
    (x : (j : ℕ) → TransversalVertex (S j) (N j) → ℝ)
    (a : I → ℝ) (b : ℕ → ℝ) (hb : Tendsto b atTop (nhds 1))
    (hx : ∀ j (i : S j), x j (Sum.inl i) = a i / b j)
    (hdata : Tendsto (fun j => maxDataWeight (fun v : ((R j)ᶜ : Finset _) => x j v))
      atTop (nhds 0)) (i : I) (ha : 0 < a i)
    (hi : ∀ᶠ j in atTop, i ∈ S j) :
    ∀ᶠ j in atTop, ∃ r, transversalRootAtom (S j) (R j) (e j) r = some i := by
  have hm : Tendsto (fun j => a i / b j) atTop (nhds (a i)) := by
    convert (tendsto_const_nhds (x := a i)).div hb (by norm_num : (1 : ℝ) ≠ 0) using 1
    simp only [div_one]
  filter_upwards [hi, hm.eventually (eventually_gt_nhds (half_lt_self ha)),
    hdata.eventually (eventually_lt_nhds (half_pos ha))] with j hij hmass hsmall
  let v : TransversalVertex (S j) (N j) := Sum.inl ⟨i, hij⟩
  have hv : v ∈ R j := by
    by_contra hout
    have hmax : x j v ≤ maxDataWeight (fun u : ((R j)ᶜ : Finset _) => x j u) := by
      unfold maxDataWeight
      apply Finset.le_max'
      apply Finset.mem_insert_of_mem
      exact Finset.mem_image.mpr
        ⟨(⟨v, Finset.mem_compl.mpr hout⟩ : ((R j)ᶜ : Finset _)), Finset.mem_univ _, rfl⟩
    have he := hx j ⟨i, hij⟩
    change x j v = a i / b j at he
    linarith only [he, hmax, hmass, hsmall]
  refine ⟨e j ⟨v, hv⟩, ?_⟩
  exact (transversalRootAtom_eq_some (S j) (R j) (e j) _ i).mpr ⟨hij, hv, rfl⟩

/-- The exact changing finite-label version of the atom-identification step. -/
theorem transversal_root_identification
    (S : ℕ → Finset I) (N : ℕ → ℕ)
    (R : (j : ℕ) → Finset (TransversalVertex (S j) (N j)))
    (e : (j : ℕ) → R j ↪ Fin q)
    (x : (j : ℕ) → TransversalVertex (S j) (N j) → ℝ)
    (a : I → ℝ) (b δ : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : Tendsto b atTop (nhds 1))
    (hδ : ∀ j, 0 ≤ δ j) (hδlim : Tendsto δ atTop (nhds 0))
    (hx : ∀ j (i : S j), x j (Sum.inl i) = a i / b j)
    (hres : ∀ j (v : Fin (N j)), x j (Sum.inr v) ≤ δ j)
    (hcover : ∀ i, ∀ᶠ j in atTop, i ∈ S j)
    {w : ℝ} (hw : 0 < w)
    (hroot : ∀ r, Tendsto (fun j => pushWeight (rootPartitionMap (R j) (e j))
      (x j) (Sum.inr r)) atTop (nhds w))
    (hdata : Tendsto (fun j => maxDataWeight (fun v : ((R j)ᶜ : Finset _) => x j v))
      atTop (nhds 0)) :
    Nonempty (I ≃ Fin q) ∧ ∀ i, a i = w := by
  apply atomic_root_identification (fun j => transversalRootAtom (S j) (R j) (e j))
    (fun j => transversalRootAtom_injective (S j) (R j) (e j)) a b δ
    (fun j r => pushWeight (rootPartitionMap (R j) (e j)) (x j) (Sum.inr r))
    hb hδlim hw hroot
  · intro j r i hr
    exact transversalRootAtom_weight (S j) (R j) (e j) (x j) a (b j) (hx j) r i hr
  · intro j r hr
    exact transversalRootAtom_residual_bound (S j) (R j) (e j) (x j) (hδ j) (hres j) r hr
  · intro i
    exact eventually_transversal_atom_captured S N R e x a b hb hx hdata i (ha i) (hcover i)

/-- Applying the actual collision theorem to transversal samples identifies
all positive class masses, without assuming any limiting root choice. -/
theorem near_extremal_transversal_atom_identification
    {m : ℕ} (hq : m + 3 ≤ q) (hthreshold : (m + 1) * (m + 2) < q)
    {α center : ℝ} (hα : α ≤ 1) (hc : center ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (m + 3) α center = 0)
    (S : ℕ → Finset I) (N : ℕ → ℕ)
    (P : (j : ℕ) → Palette (m + 3) (TransversalVertex (S j) (N j)))
    (hP : ∀ j, (P j).Rainbow)
    (R : (j : ℕ) → Finset (TransversalVertex (S j) (N j)))
    (hR : ∀ j, (R j).card ≤ q)
    (x : (j : ℕ) → TransversalVertex (S j) (N j) → ℝ)
    (hprob : ∀ j, IsProbabilityWeight (x j))
    (hcapacity : ∀ j, lagrangian ((P j).induce (R j)ᶜ) ≤ α)
    (hnear : Tendsto (fun j => weightedValue (P j) (x j)) atTop (nhds (phi q (m + 3) α)))
    (a : I → ℝ) (b δ : ℕ → ℝ)
    (ha : ∀ i, 0 < a i) (hb : Tendsto b atTop (nhds 1))
    (hδ : ∀ j, 0 ≤ δ j) (hδlim : Tendsto δ atTop (nhds 0))
    (hx : ∀ j (i : S j), x j (Sum.inl i) = a i / b j)
    (hres : ∀ j (v : Fin (N j)), x j (Sum.inr v) ≤ δ j)
    (hcover : ∀ i, ∀ᶠ j in atTop, i ∈ S j) :
    Nonempty (I ≃ Fin q) ∧ ∀ i, a i = center / q := by
  have hlimits := rootPartition_near_extremal_convergence hq hthreshold hα hc hzero
    P hP R hR x hprob hcapacity hnear
  have hw : 0 < center / (q : ℝ) := div_pos hc.1 (Nat.cast_pos.mpr (by omega))
  exact transversal_root_identification S N R (fun j => rootLabel (R j) (hR j))
    x a b δ ha hb hδ hδlim hx hres hcover hw hlimits.2.1 hlimits.2.2

end SingletonTransfer.Structure
