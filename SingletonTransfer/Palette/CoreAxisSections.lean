module

public import SingletonTransfer.Palette.CoreAxisAuxiliary
public import SingletonTransfer.Weighted.SetSections

/-! # Literal root sections through core and auxiliary type vertices -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I] [Nontrivial I]
  {B : I → Type v} {A : I → Type w}

def sectionPoint (j : I) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) : TypeSpace B A :=
  ⟨(Equiv.piSplitAt j (fun i => B i ⊕ A i)).symm (v, fun i => Sum.inr (x i)), by
    obtain ⟨i, hij⟩ := exists_ne j
    exact ⟨i, x ⟨i, hij⟩, by simp only [Equiv.piSplitAt_symm_apply, hij, dite_false]⟩⟩

omit [Fintype I] [Nonempty I] in
@[simp] theorem sectionPoint_self (j : I) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) : (sectionPoint j v x).val j = v := by
  simp only [sectionPoint, Equiv.piSplitAt_symm_apply, dite_true]

omit [Fintype I] [Nonempty I] in
theorem sectionPoint_other (j : I) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) (i : I) (hij : i ≠ j) :
    (sectionPoint j v x).val i = Sum.inr (x ⟨i, hij⟩) := by
  simp only [sectionPoint, Equiv.piSplitAt_symm_apply, hij, dite_false]

omit [Fintype I] in
theorem sectionPoint_aux (j : I) (a : A j) (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    sectionPoint (B := B) j (Sum.inr a) x = auxPoint ((Equiv.piSplitAt j A).symm (a, x)) := by
  apply Subtype.ext
  funext i
  by_cases hij : i = j
  · subst i
    simp only [sectionPoint_self, auxPoint_val, Equiv.piSplitAt_symm_apply, dite_true]
  · simp only [sectionPoint_other j _ x i hij, auxPoint_val, Equiv.piSplitAt_symm_apply, hij, dite_false]

omit [Fintype I] [Nonempty I] in
@[simp] theorem sectionPoint_core (j : I) (b : B j) (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    sectionPoint j (Sum.inl b) x = point j b x := by
  apply Subtype.ext
  rfl

variable [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {R : Type*} [DecidableEq R]

def rootSection (χ : TypeSpace B A → Option R) (j : I) (l : R) (v : B j ⊕ A j) :
    Finset (∀ i : {i : I // i ≠ j}, A i.val) :=
  univ.filter fun x => χ (sectionPoint j v x) = some l

omit [Nonempty I] [∀ i, DecidableEq (A i)] in
@[simp] theorem mem_rootSection (χ : TypeSpace B A → Option R) (j : I) (l : R) (v : B j ⊕ A j)
    (x : ∀ i : {i : I // i ≠ j}, A i.val) :
    x ∈ rootSection χ j l v ↔ χ (sectionPoint j v x) = some l := by
  simp only [rootSection, mem_filter, mem_univ, true_and]

def rootMass (χ : TypeSpace B A → Option R) (j : I) (l : R) (v : B j ⊕ A j) : ℝ :=
  mass (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val))) (rootSection χ j l v)

omit [∀ i, DecidableEq (A i)] in
theorem rootSection_aux (χ : TypeSpace B A → Option R) (j : I) (l : R) (a : A j) :
    rootSection χ j l (Sum.inr a) = coordinateSection (RootPartition.fiber (auxColor χ) l) j a := by
  ext x
  simp only [mem_rootSection, mem_coordinateSection, RootPartition.mem_fiber, sectionPoint_aux,
    auxColor, Function.comp_apply]

omit [∀ i, DecidableEq (A i)] in
theorem rootMass_aux [∀ i, Nonempty (A i)] (χ : TypeSpace B A → Option R) (j : I) (l : R) (a : A j) :
    rootMass χ j l (Sum.inr a) =
      coordinateMean (fun i => uniformWeight (A i)) (indicator (RootPartition.fiber (auxColor χ) l)) j a := by
  rw [rootMass, rootSection_aux, mass_coordinateSection (fun _ => isProbabilityWeight_uniformWeight)]

omit [Nonempty I] [∀ i, DecidableEq (A i)] in
theorem rootMass_nonneg [∀ i, Nonempty (A i)] (χ : TypeSpace B A → Option R)
    (j : I) (l : R) (v : B j ⊕ A j) : 0 ≤ rootMass χ j l v :=
  mass_nonneg (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight)).1 _

omit [Nonempty I] in
theorem sum_rootMass_eq_bad [Fintype R] [∀ i, Nonempty (A i)]
    (χ : TypeSpace B A → Option R) (j : I) (v : B j ⊕ A j) :
    ∑ l, rootMass χ j l v =
      mass (piWeight (fun i : {i : I // i ≠ j} => uniformWeight (A i.val)))
        (univ.filter fun x => χ (sectionPoint j v x) ≠ none) := by
  let c (x : ∀ i : {i : I // i ≠ j}, A i.val) := χ (sectionPoint j v x)
  have he (l : R) : rootSection χ j l v = RootPartition.fiber c l := by
    ext x
    simp only [mem_rootSection, RootPartition.mem_fiber, c]
  have hb : (univ.filter fun x => χ (sectionPoint j v x) ≠ none) = (RootPartition.data c)ᶜ := by
    ext x
    simp only [mem_filter, mem_univ, true_and, mem_compl, RootPartition.mem_data, c]
  simp only [rootMass, he, hb]
  rw [mass_compl_eq_one_sub (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))]
  have h := RootPartition.data_mass_add_root_masses c
    (isProbabilityWeight_pi (fun _ => isProbabilityWeight_uniformWeight))
  linarith only [h]

end SingletonTransfer.CoreAxis
