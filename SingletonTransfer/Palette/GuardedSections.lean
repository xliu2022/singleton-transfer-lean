module

public import SingletonTransfer.Palette.DirectedCrossThreshold
public import SingletonTransfer.Palette.DirectedSectionClosure

/-! Sections through arbitrary full vertices, with all complementary coordinates in the guard. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open Finset WeightedKernel Reduced.Sampling InjectionChannel

universe u v w
variable {I : Type u} [Fintype I] [DecidableEq I]
  {V : I → Type v} {X : I → Type w}
  [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

def guardedPoint (g : ∀ i, X i → V i) (i : I) (v : V i)
    (z : ∀ j : {j : I // j ≠ i}, X j.val) : ∀ j, V j :=
  (Equiv.piSplitAt i V).symm (v,fun j => g j.val (z j))

def guardedSection (U : Finset (∀ i, V i)) (g : ∀ i, X i → V i) (i : I) (v : V i) :
    Finset (∀ j : {j : I // j ≠ i}, X j.val) :=
  univ.filter (fun z => guardedPoint g i v z ∈ U)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (X i)] in
@[simp] theorem mem_guardedSection (U : Finset (∀ i, V i)) (g : ∀ i, X i → V i)
    (i : I) (v : V i) (z : ∀ j : {j : I // j ≠ i}, X j.val) :
    z ∈ guardedSection U g i v ↔ guardedPoint g i v z ∈ U := by
  simp only [guardedSection,mem_filter,mem_univ,true_and]

def guardedRestriction (U : Finset (∀ i, V i)) (g : ∀ i, X i → V i) : Finset (∀ i, X i) :=
  univ.filter (fun x => (fun i => g i (x i)) ∈ U)

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (X i)] in
@[simp] theorem mem_guardedRestriction (U : Finset (∀ i, V i)) (g : ∀ i, X i → V i)
    (x : ∀ i, X i) : x ∈ guardedRestriction U g ↔ (fun i => g i (x i)) ∈ U := by
  simp only [guardedRestriction,mem_filter,mem_univ,true_and]

omit [Fintype I] [∀ i, Fintype (V i)] [∀ i, DecidableEq (V i)]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem guardedPoint_guard (g : ∀ i, X i → V i) (i : I) (a : X i)
    (z : ∀ j : {j : I // j ≠ i}, X j.val) :
    guardedPoint g i (g i a) z =
      fun j => g j ((Equiv.piSplitAt i X).symm (a,z) j) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [guardedPoint,Equiv.piSplitAt_symm_apply,dite_true]
  · simp only [guardedPoint,Equiv.piSplitAt_symm_apply,hji,dite_false]

omit [∀ i, Fintype (V i)] [∀ i, DecidableEq (X i)] in
theorem guardedSection_at_guard (U : Finset (∀ i, V i)) (g : ∀ i, X i → V i)
    (i : I) (a : X i) :
    guardedSection U g i (g i a) = coordinateSection (guardedRestriction U g) i a := by
  ext z
  simp only [mem_guardedSection,mem_coordinateSection,mem_guardedRestriction,guardedPoint_guard]

theorem Independent.guardedRestriction {P : ∀ i, Palette 3 (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi P).Independent U) (g : ∀ i, X i → V i) :
    (pi (fun i => (P i).clone (g i))).Independent (guardedRestriction U g) := by
  intro t ht hall
  apply hU (fun j i => g i (t j i))
  · apply mem_pi.mpr
    intro i
    exact mem_clone.mp ((mem_pi.mp ht) i)
  · intro j
    exact (mem_guardedRestriction U g (t j)).mp (hall j)

theorem Independent.no_guarded_section_tuple {P : ∀ i, Palette 3 (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi P).Independent U) (g : ∀ i, X i → V i)
    (i : I) (a : Fin 3 → V i) (ha : a ∈ (P i).tuples)
    (z : Fin 3 → (∀ j : {j : I // j ≠ i}, X j.val))
    (hz : ∀ l, z l ∈ guardedSection U g i (a l))
    (he : z ∈ (pi (fun j : {j : I // j ≠ i} => (P j.val).clone (g j.val))).tuples) : False := by
  let w (l : Fin 3) := guardedPoint g i (a l) (z l)
  have hw : w ∈ (pi P).tuples := by
    apply mem_pi.mpr
    intro j
    by_cases hji : j = i
    · subst j
      have hf : (fun l => w l i) = a := by
        funext l
        simp only [w,guardedPoint,Equiv.piSplitAt_symm_apply,dite_true]
      rwa [hf]
    · have hf : (fun l => w l j) = fun l => g j (z l ⟨j,hji⟩) := by
        funext l
        simp only [w,guardedPoint,Equiv.piSplitAt_symm_apply,hji,dite_false]
      rw [hf]
      exact mem_clone.mp ((mem_pi.mp he) ⟨j,hji⟩)
  exact hU w hw (fun l => (mem_guardedSection U g i (a l) (z l)).mp (hz l))

theorem Independent.guarded_large_sections_forbid_tuple {P : ∀ i, Palette 3 (V i)}
    {U : Finset (∀ i, V i)} (hU : (pi P).Independent U) (g : ∀ i, X i → V i)
    (hR : ∀ i, (P i).Rainbow) {r ε : ℝ}
    (hr : 0 < r) (hr16 : r ≤ 1/16) (hε : 0 ≤ ε) (hεr : ε ≤ 16*r^2)
    (hP : ∀ i, ((P i).clone (g i)).HasMinCodegree ((1-r)*Fintype.card (X i)))
    (hn : ∀ i, 1 < Fintype.card (X i)) (herr : ∀ i, error (Fin 1) (X i) ≤ ε)
    (i : I) (a b c : V i)
    (ha : 128*r^2 < mass (piWeight (fun j : {j : I // j ≠ i} => uniformWeight (X j.val)))
      (guardedSection U g i a))
    (hb : 128*r^2 < mass (piWeight (fun j : {j : I // j ≠ i} => uniformWeight (X j.val)))
      (guardedSection U g i b))
    (hc : 3/4 ≤ mass (piWeight (fun j : {j : I // j ≠ i} => uniformWeight (X j.val)))
      (guardedSection U g i c)) : ![a,b,c] ∉ (P i).tuples := by
  intro ht
  obtain ⟨x,hx,y,hy,z,hz,he⟩ := exists_directed_cross_tuple
    (fun j : {j : I // j ≠ i} => (P j.val).clone (g j.val))
    (fun j => (hR j.val).clone (g j.val)) hr hr16 hε hεr (fun j => hP j.val)
    (fun j => hn j.val) (fun j => herr j.val)
    (guardedSection U g i a) (guardedSection U g i b) (guardedSection U g i c) ha hb hc
  apply hU.no_guarded_section_tuple g i ![a,b,c] ht ![x,y,z] _ he
  intro l
  fin_cases l
  · exact hx
  · exact hy
  · exact hz

end SingletonTransfer.Palette
