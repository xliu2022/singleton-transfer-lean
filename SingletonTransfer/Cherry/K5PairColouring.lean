module

public import SingletonTransfer.Cherry.K5PairDensity

/-! Exact colour and monochromatic-cherry transfer from the actual pair classes. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.ReducedGraph

open Cherry WeightedKernel K5Averaging
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I]

def pairColour (R : ReducedGraph 3 I) (C : Cherry.ReducedColouring R)
    (i j : I) (x : R.PairSample) : Bool :=
  if h : i ≠ j then C (indexPair i j h) (x (indexPair i j h)) else false

theorem pairColour_apply (R : ReducedGraph 3 I) (C : Cherry.ReducedColouring R)
    (i j : I) (hij : i ≠ j) (x : R.PairSample) :
    R.pairColour C i j x = C (indexPair i j hij) (x (indexPair i j hij)) := by
  rw [pairColour, dite_eq_left hij]

theorem pairColour_symmetric (R : ReducedGraph 3 I) (C : Cherry.ReducedColouring R) :
    PairSystem.SymmetricColouring (R.pairColour C) := by
  intro i j x
  by_cases hij : i = j
  · subst j
    rfl
  · rw [R.pairColour_apply C i j hij x,R.pairColour_apply C j i (Ne.symm hij) x]
    exact congrArg (fun p : Face 2 I => C p (x p)) (indexPair_swap i j hij)

theorem pairColour_of_matches (R : ReducedGraph 3 I) (C : Cherry.ReducedColouring R)
    (χ a : R.PairSample) (i j : I) (hij : i ≠ j)
    (h : R.pairMatches χ a i j) (p : Face 2 I) (hp : p.val = {i,j}) :
    C p (χ p) = R.pairColour C i j a := by
  rw [h p hp,R.pairColour_apply C i j hij a]
  exact congrArg (fun p : Face 2 I => C p (a p)) (Subtype.ext hp)

variable [Fintype I]

theorem sampleWeight_pos (R : ReducedGraph 3 I) (x : R.PairSample) :
    0 < R.sampleWeight x := by
  apply Finset.prod_pos
  intro p _
  exact one_div_pos.mpr (Nat.cast_pos.mpr (R.size_pos p))

theorem pairColour_event_pos (R : ReducedGraph 3 I) (C : Cherry.ReducedColouring R)
    (i j : I) (hij : i ≠ j) (c : Bool)
    (hc : ∃ v, C (indexPair i j hij) v = c) :
    0 < event R.sampleWeight (fun x => R.pairColour C i j x = c) := by
  obtain ⟨v,hv⟩ := hc
  let p := indexPair i j hij
  let x : R.PairSample := Function.update R.defaultSection p v
  have hx : R.pairColour C i j x = c := by
    rw [R.pairColour_apply C i j hij x]
    change C p (Function.update R.defaultSection p v p) = c
    rw [Function.update_self]
    exact hv
  rw [event_eq_mass]
  apply (R.sampleWeight_pos x).trans_le
  unfold mass
  refine Finset.single_le_sum (fun y _ => R.probability_sampleWeight.1 y) ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact hx

theorem bicoloured_pairSystem {R : ReducedGraph 3 I} {C : Cherry.ReducedColouring R}
    (h : Cherry.Bicoloured R C) :
    R.pairSystem.Bicoloured R.sampleWeight (R.pairColour C) := by
  refine ⟨R.pairColour_symmetric C,?_,?_⟩
  · intro i j hij c
    exact R.pairColour_event_pos C i j hij c (h.1 _ c)
  · intro i j k hij hik hjk a b c hedge hmono
    obtain ⟨e,he,χ,hχ,ha,hb,hc⟩ := hedge
    apply h.2 e (R.sectionTuple χ e) hχ
    refine ⟨R.pairColour C i j a,?_⟩
    intro l
    let p := KGraph.faceTuple e.val e.property l
    have hp : p.val ⊆ {i,j,k} := he ▸ KGraph.faceTuple_subset e.val e.property l
    rcases pair_subset_triple_cases p i j k hp with hp | hp | hp
    · exact R.pairColour_of_matches C χ a i j hij ha p hp
    · exact (R.pairColour_of_matches C χ b i k hik hb p hp).trans hmono.1.symm
    · exact (R.pairColour_of_matches C χ c j k hjk hc p hp).trans
        (hmono.1.trans hmono.2).symm

theorem monochromaticCompletionDense_pairSystem
    {R : ReducedGraph 3 I} {C : Cherry.ReducedColouring R} {d : ℝ}
    (h : Cherry.MonochromaticCompletionDense R C d) :
    R.pairSystem.MonochromaticCompletionDense R.sampleWeight (R.pairColour C) d := by
  intro i j k hij hik hjk a b hab
  obtain ⟨e,l,χ,he,hl,ha,hb,heq⟩ := R.pairEdge_completion_mean i j k hij hik hjk a b
  change d ≤ event R.sampleWeight (fun c => R.pairEdge i j k a b c)
  rw [heq]
  apply h e l (R.sectionTuple χ e)
  refine ⟨R.pairColour C i j a,?_⟩
  intro t htl
  let p := KGraph.faceTuple e.val e.property t
  have hp : p.val ⊆ {i,j,k} := he ▸ KGraph.faceTuple_subset e.val e.property t
  rcases pair_subset_triple_cases p i j k hp with hp | hp | hp
  · exact R.pairColour_of_matches C χ a i j hij ha p hp
  · exact (R.pairColour_of_matches C χ b i k hik hb p hp).trans hab.symm
  · exact (htl (KGraph.faceTuple_injective e.val e.property (Subtype.ext (hp.trans hl.symm)))).elim

end SingletonTransfer.ReducedGraph
