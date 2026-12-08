module

public import SingletonTransfer.Structure.JoinProfiles

/-!
# Exact homomorphism formula for weighted root extensions

Every map into data plus roots is decomposed bijectively into a root labelling
and a map on its data vertices.  The homomorphism condition separates into
the original two-shadow constraint and the induced-data homomorphism.  This
file proves the finite counting identity underlying the join profile map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open Palette WeightedKernel
open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u v
variable {k q : ℕ} {I : Type u} {D : Type v} [Fintype I]

def sumRootLabel : D ⊕ Fin q → Option (Fin q)
  | Sum.inl _ => none
  | Sum.inr r => some r

def mapWithRootLabels (l : I → Option (Fin q)) (f : rootDataColors l → D) (v : I) :
    D ⊕ Fin q :=
  match h : l v with
  | none => Sum.inl (f ⟨v, (mem_rootDataColors l v).mpr h⟩)
  | some r => Sum.inr r

@[simp] theorem sumRootLabel_mapWithRootLabels (l : I → Option (Fin q))
    (f : rootDataColors l → D) (v : I) :
    sumRootLabel (mapWithRootLabels l f v) = l v := by
  unfold mapWithRootLabels
  split <;> simp_all [sumRootLabel]

@[simp] theorem mapWithRootLabels_data (l : I → Option (Fin q))
    (f : rootDataColors l → D) (v : rootDataColors l) :
    mapWithRootLabels l f v.val = Sum.inl (f v) := by
  have h := (mem_rootDataColors l v.val).mp v.property
  unfold mapWithRootLabels
  split <;> simp_all

@[simp] theorem mapWithRootLabels_eq_inr (l : I → Option (Fin q))
    (f : rootDataColors l → D) (v : I) (r : Fin q) :
    mapWithRootLabels l f v = Sum.inr r ↔ l v = some r := by
  unfold mapWithRootLabels
  split <;> simp_all

def rootLabelMapEquiv : (Σ l : I → Option (Fin q), rootDataColors l → D) ≃
    (I → D ⊕ Fin q) := Equiv.ofBijective (fun a => mapWithRootLabels a.1 a.2) (by
  constructor
  · rintro ⟨l, f⟩ ⟨l', f'⟩ he
    have hl : l = l' := by
      funext v
      simpa only [sumRootLabel_mapWithRootLabels] using
        congrArg sumRootLabel (congrFun he v)
    cases hl
    have hf : f = f' := by
      funext v
      apply Sum.inl_injective
      simpa only [mapWithRootLabels_data] using congrFun he v.val
    cases hf
    rfl
  · intro g
    let l : I → Option (Fin q) := sumRootLabel ∘ g
    let f : rootDataColors l → D := fun v =>
      match h : g v.val with
      | Sum.inl d => d
      | Sum.inr r => False.elim (by
          have hv := (mem_rootDataColors l v.val).mp v.property
          simp [l, Function.comp_def, h, sumRootLabel] at hv)
    refine ⟨⟨l, f⟩, ?_⟩
    funext v
    cases hg : g v with
    | inl d =>
      have hl : l v = none := by simp [l, Function.comp_def, hg, sumRootLabel]
      let x : rootDataColors l := ⟨v, (mem_rootDataColors l v).mpr hl⟩
      have hx := mapWithRootLabels_data l f x
      have hfx : f x = d := by
        dsimp [f, x]
        split <;> simp_all
      simpa only [hfx] using hx
    | inr r =>
      exact (mapWithRootLabels_eq_inr l f v r).mpr
        (by simp [l, Function.comp_def, hg, sumRootLabel]))

variable [Fintype D]

/-- Cross-edges impose their root pair constraints even when some other
vertices of that same edge are sent to data. -/
theorem mapWithRootLabels_hom_iff (A : Palette k I) (P : Palette k D)
    (l : I → Option (Fin q)) (f : rootDataColors l → D) :
    mapWithRootLabels l f ∈ homFunctions A (P.rootExtension q) ↔
      NoRepeatedRootLabels A l ∧ f ∈ homFunctions (A.induce (rootDataColors l)) P := by
  constructor
  · intro hf
    constructor
    · intro t ht i j r hi hj
      exact rootExtension_distinctRoots P (mem_homFunctions.mp hf t ht) i j r
        ((mapWithRootLabels_eq_inr l f (t i) r).mpr hi)
        ((mapWithRootLabels_eq_inr l f (t j) r).mpr hj)
    · apply mem_homFunctions.mpr
      intro t ht
      have h := mem_homFunctions.mp hf (Subtype.val ∘ t) (mem_induce.mp ht)
      have he : mapWithRootLabels l f ∘ (Subtype.val ∘ t) = Sum.inl ∘ (f ∘ t) := by
        funext i
        exact mapWithRootLabels_data l f (t i)
      rw [he] at h
      exact (inl_mem_rootExtension_iff P (f ∘ t)).mp h
  · rintro ⟨hl, hf⟩
    apply mem_homFunctions.mpr
    intro t ht
    by_cases hr : ∃ i r, l (t i) = some r
    · apply mem_rootExtension.mpr
      right
      constructor
      · obtain ⟨i, r, hi⟩ := hr
        exact ⟨i, r, (mapWithRootLabels_eq_inr l f (t i) r).mpr hi⟩
      · intro i j r hi hj
        exact hl t ht i j r ((mapWithRootLabels_eq_inr l f (t i) r).mp hi)
          ((mapWithRootLabels_eq_inr l f (t j) r).mp hj)
    · have hnone : ∀ i, l (t i) = none := by
        intro i
        cases hi : l (t i) with
        | none => rfl
        | some r => exact (hr ⟨i, r, hi⟩).elim
      let td : Fin k → rootDataColors l :=
        fun i => ⟨t i, (mem_rootDataColors l (t i)).mpr (hnone i)⟩
      have htd : td ∈ (A.induce (rootDataColors l)).tuples := mem_induce.mpr ht
      apply mem_rootExtension.mpr
      left
      refine ⟨f ∘ td, mem_homFunctions.mp hf td htd, ?_⟩
      funext i
      exact (mapWithRootLabels_data l f (td i)).symm

omit [Fintype D] in
/-- Independent sampling weights factor into the label weight and the weights
of the data vertices; isolated vertices are included in both products. -/
theorem mapWithRootLabels_weight (l : I → Option (Fin q))
    (f : rootDataColors l → D) (b w : ℝ) (μ : D → ℝ) :
    (∏ i, Sum.elim (fun d => b * μ d) (fun _ : Fin q => w)
      (mapWithRootLabels l f i)) =
      (∏ i, rootLabelWeight b w (l i)) * (∏ i : rootDataColors l, μ (f i)) := by
  have hpoint (i : I) :
      Sum.elim (fun d => b * μ d) (fun _ : Fin q => w) (mapWithRootLabels l f i) =
      rootLabelWeight b w (l i) *
        (if hi : i ∈ rootDataColors l then μ (f ⟨i, hi⟩) else 1) := by
    by_cases hi : i ∈ rootDataColors l
    · have hn := (mem_rootDataColors l i).mp hi
      have hm := mapWithRootLabels_data l f ⟨i, hi⟩
      simp only [hm, Sum.elim_inl, hn, rootLabelWeight, dite_eq_left hi]
    · cases hl : l i with
      | none => exact (hi ((mem_rootDataColors l i).mpr hl)).elim
      | some r =>
        have hm := (mapWithRootLabels_eq_inr l f i r).mpr hl
        simp only [hm, Sum.elim_inr, rootLabelWeight, dite_eq_right hi, mul_one]
  simp_rw [hpoint]
  rw [Finset.prod_mul_distrib, Fintype.prod_dite]
  simp only [Finset.prod_const_one, mul_one]
  congr 2
  ext x
  simp

/-- Exact finite weighted homomorphism formula for the root extension. -/
theorem homDensity_rootExtension (A : Palette k I) (P : Palette k D)
    (b w : ℝ) (μ : D → ℝ) :
    homDensity A (P.rootExtension q) (Sum.elim (fun d => b * μ d) (fun _ => w)) =
      ∑ l : I → Option (Fin q),
        if NoRepeatedRootLabels A l then
          (∏ i, rootLabelWeight b w (l i)) *
            homDensity (A.induce (rootDataColors l)) P μ else 0 := by
  rw [homDensity_eq_mean]
  simp only [mean, indicator, mul_ite, mul_one, mul_zero, piWeight]
  rw [← (rootLabelMapEquiv (I := I) (D := D) (q := q)).sum_comp]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro l _
  change (∑ f : rootDataColors l → D,
    if mapWithRootLabels l f ∈ homFunctions A (P.rootExtension q) then
      (∏ i, Sum.elim (fun d => b * μ d) (fun _ => w) (mapWithRootLabels l f i)) else 0) = _
  simp_rw [mapWithRootLabels_hom_iff, mapWithRootLabels_weight]
  by_cases hl : NoRepeatedRootLabels A l
  · simp only [hl, true_and, ite_true]
    rw [homDensity_eq_mean]
    simp only [mean, indicator, mul_ite, mul_one, mul_zero, piWeight, Finset.mul_sum]
    congr 2
    exact Subsingleton.elim _ _
  · simp only [hl, false_and, ite_false, Finset.sum_const_zero]

end SingletonTransfer.Structure
