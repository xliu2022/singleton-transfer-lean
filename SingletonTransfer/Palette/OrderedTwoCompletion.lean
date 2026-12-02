module

public import SingletonTransfer.Weighted.OrderedTwoFill
public import SingletonTransfer.Weighted.PrescribedRetainedImages
public import SingletonTransfer.Palette.CompletionDegree
public import SingletonTransfer.Weighted.UniformDirectedKernel

/-! Ordered two-position completion links and their actual original-host degree bounds. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open PrescribedInjection TestSystem Finset WeightedKernel Reduced.Sampling

universe u
variable {k : ℕ} {X : Type u} [Fintype X] [DecidableEq X]
attribute [local instance] Classical.propDecidable

def orderedCompletion (P : Palette k X) (p q : Fin k) (a : twoRest p q ↪ X) (x y : X) : Prop :=
  fillTwo p q a x y ∈ P.tuples

def orderedCompletionSet (P : Palette k X) (p q : Fin k) (a : twoRest p q ↪ X) (x : X) : Finset X :=
  P.completionSet q (fillPrefix p q a x)

omit [DecidableEq X] in
@[simp] theorem mem_orderedCompletionSet (P : Palette k X) {p q : Fin k} (hpq : p ≠ q)
    (a : twoRest p q ↪ X) (x y : X) :
    y ∈ P.orderedCompletionSet p q a x ↔ P.orderedCompletion p q a x y := by
  simp only [orderedCompletionSet,mem_completionSet,completeTuple_fillPrefix hpq,orderedCompletion]

omit [DecidableEq X] in
theorem HasMinCodegree.orderedCompletionSet {P : Palette k X} {d : ℝ}
    (hP : P.HasMinCodegree d) (p q : Fin k) (a : twoRest p q ↪ X) {x : X}
    (hx : x ∉ Set.range (a : twoRest p q → X)) :
    d ≤ ((P.orderedCompletionSet p q a x).card : ℝ) :=
  hP q _ (fillPrefix_injective a a.injective (fun j he => hx ⟨j,he.symm⟩))

omit [DecidableEq X] in
theorem Rainbow.orderedCompletion_avoids {P : Palette k X} (hR : P.Rainbow)
    {p q : Fin k} (hpq : p ≠ q) (a : twoRest p q ↪ X) {x y : X}
    (hy : y ∈ P.orderedCompletionSet p q a x) :
    y ≠ x ∧ y ∉ Set.range (a : twoRest p q → X) := by
  constructor
  · have hh := hR.completion_ne hy ⟨p,hpq⟩
    simpa only [fillPrefix_fixed hpq] using hh
  · rintro ⟨j,hj⟩
    have hh := hR.completion_ne hy ⟨j.val,(mem_twoRest.mp j.property).2⟩
    exact hh (by simpa only [fillPrefix_retained] using hj.symm)

def swapAnchor {p q : Fin k} (a : twoRest p q ↪ X) : twoRest q p ↪ X :=
  ⟨swapRetained p q a,swapRetained_injective a.injective⟩

omit [Fintype X] [DecidableEq X] in
theorem range_swapAnchor {p q : Fin k} (a : twoRest p q ↪ X) (x : X) :
    x ∈ Set.range (swapAnchor a : twoRest q p → X) ↔ x ∈ Set.range (a : twoRest p q → X) := by
  constructor
  · rintro ⟨j,hj⟩
    exact ⟨⟨j.val,mem_twoRest.mpr ⟨(mem_twoRest.mp j.property).2,(mem_twoRest.mp j.property).1⟩⟩,hj⟩
  · rintro ⟨j,hj⟩
    exact ⟨⟨j.val,mem_twoRest.mpr ⟨(mem_twoRest.mp j.property).2,(mem_twoRest.mp j.property).1⟩⟩,hj⟩

omit [Fintype X] [DecidableEq X] in
theorem orderedCompletion_swap (P : Palette k X) {p q : Fin k} (hpq : p ≠ q)
    (a : twoRest p q ↪ X) (x y : X) :
    P.orderedCompletion q p (swapAnchor a) y x ↔ P.orderedCompletion p q a x y := by
  unfold orderedCompletion
  rw [show (swapAnchor a : twoRest q p → X) = swapRetained p q a by rfl,fillTwo_swap hpq]

theorem orderedCompletion_unused_card (P : Palette k X) (hR : P.Rainbow)
    {S : Finset (Fin k)} (A : S ↪ X) {p q : Fin k} (hpq : p ≠ q) (a : twoRest p q ↪ X)
    (hA : ∀ v, v ∈ Set.range (A : S → X) ↔ v ∈ Set.range (a : twoRest p q → X))
    (x : FreeVal A) :
    (univ.filter (fun y : FreeVal A => P.orderedCompletion p q a x.val y.val)).card =
      (P.orderedCompletionSet p q a x.val).card := by
  apply card_bij (fun y _ => y.val)
  · intro y hy
    exact (mem_orderedCompletionSet P hpq a x.val y.val).mpr (mem_filter.mp hy).2
  · intro y _ z _ he
    exact Subtype.ext he
  · intro y hy
    have hyA : y ∉ Set.range (A : S → X) := fun he =>
      (hR.orderedCompletion_avoids hpq a hy).2 ((hA y).mp he)
    exact ⟨⟨y,hyA⟩,mem_filter.mpr ⟨mem_univ _,(mem_orderedCompletionSet P hpq a x.val y).mp hy⟩,rfl⟩

theorem HasMinCodegree.exists_orderedCompletion_kernel {P : Palette k X} {r : ℝ}
    (hP : P.HasMinCodegree ((1-r)*Fintype.card X)) (hR : P.Rainbow)
    (hr : 0 < r) (hr3 : r ≤ 1/3) {S : Finset (Fin k)} (A : S ↪ X)
    {p q : Fin k} (hpq : p ≠ q) (a : twoRest p q ↪ X)
    (hA : ∀ v, v ∈ Set.range (A : S → X) ↔ v ∈ Set.range (a : twoRest p q → X))
    [Nonempty (FreeVal A)] :
    ∃ K : FreeVal A → FreeVal A → ℝ,
      (∀ y x, 0 ≤ K y x) ∧ Supported (fun y x => P.orderedCompletion p q a x.val y.val) K ∧
      DoublyStochastic (uniformWeight (FreeVal A)) K ∧
      MeanZeroBound (uniformWeight (FreeVal A)) K (3*r) := by
  have hcard : (Fintype.card (FreeVal A) : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Fintype.card_subtype_le (fun x => x ∉ Set.range (A : S → X))
  have hscale := mul_le_mul_of_nonneg_left hcard (show 0 ≤ 1-r by linarith only [hr3])
  apply exists_uniform_directed_mixingKernel (fun y x : FreeVal A => P.orderedCompletion p q a x.val y.val) hr hr3
  · intro y
    have he : (univ.filter (fun x : FreeVal A => P.orderedCompletion p q a x.val y.val)) =
        univ.filter (fun x : FreeVal A => P.orderedCompletion q p (swapAnchor a) y.val x.val) := by
      ext x
      simp only [mem_filter,mem_univ,true_and,orderedCompletion_swap P hpq]
    rw [he,orderedCompletion_unused_card P hR A hpq.symm (swapAnchor a)
      (fun v => (hA v).trans (range_swapAnchor a v).symm)]
    exact hscale.trans (hP.orderedCompletionSet q p (swapAnchor a)
      (fun hy => y.property ((hA y.val).mpr ((range_swapAnchor a y.val).mp hy))))
  · intro x
    rw [orderedCompletion_unused_card P hR A hpq a hA]
    exact hscale.trans (hP.orderedCompletionSet p q a (fun hx => x.property ((hA x.val).mpr hx)))

end SingletonTransfer.Palette
