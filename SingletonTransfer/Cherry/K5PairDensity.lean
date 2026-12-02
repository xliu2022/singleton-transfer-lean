module

public import SingletonTransfer.Cherry.K5PairIncidence

/-! Exact completion degrees and pair colours on the common sample space. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

universe u

def indexPair {I : Type u} [DecidableEq I] (i j : I) (hij : i ≠ j) : Face 2 I :=
  ⟨{i,j}, by simp [hij]⟩

def indexTriple {I : Type u} [DecidableEq I] (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) : Face 3 I :=
  ⟨{i,j,k}, by simp [hij,hik,hjk]⟩

theorem indexPair_swap {I : Type u} [DecidableEq I] (i j : I) (hij : i ≠ j) :
    indexPair i j hij = indexPair j i hij.symm :=
  Subtype.ext (Finset.pair_comm i j)

theorem indexPair_ne_left {I : Type u} [DecidableEq I] (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) :
    indexPair i j hij ≠ indexPair i k hik := by
  intro h
  have hval : ({i,j} : Finset I) = {i,k} := congrArg Subtype.val h
  have hm : j ∈ ({i,k} : Finset I) := by
    rw [← hval]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j)
  simp only [Finset.mem_insert, Finset.mem_singleton, hij.symm, hjk, false_or] at hm

end SingletonTransfer.Cherry

namespace SingletonTransfer.ReducedGraph

open Cherry WeightedKernel K5Averaging
open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I]

theorem pairMatches_iff (R : ReducedGraph 3 I) (χ x : R.PairSample)
    (i j : I) (hij : i ≠ j) :
    R.pairMatches χ x i j ↔ χ (indexPair i j hij) = x (indexPair i j hij) := by
  constructor
  · intro h
    exact h _ rfl
  · intro h p hp
    have heq : p = indexPair i j hij := Subtype.ext hp
    subst p
    exact h

theorem pairEdge_iff_of_matches (R : ReducedGraph 3 I) (i j k : I)
    (a b c χ : R.PairSample) (e : Face 3 I) (he : e.val = {i,j,k})
    (ha : R.pairMatches χ a i j) (hb : R.pairMatches χ b i k)
    (hc : R.pairMatches χ c j k) :
    R.pairEdge i j k a b c ↔ R.sectionTuple χ e ∈ R.tuples e := by
  constructor
  · rintro ⟨e',he',ψ,hψ,hψa,hψb,hψc⟩
    have heq : e' = e := Subtype.ext (he'.trans he.symm)
    subst e'
    have htuple : R.sectionTuple χ e = R.sectionTuple ψ e := by
      funext l
      let p := KGraph.faceTuple e.val e.property l
      have hp : p.val ⊆ {i,j,k} := he ▸ KGraph.faceTuple_subset e.val e.property l
      rcases pair_subset_triple_cases p i j k hp with h | h | h
      · exact (ha p h).trans (hψa p h).symm
      · exact (hb p h).trans (hψb p h).symm
      · exact (hc p h).trans (hψc p h).symm
    rw [htuple]
    exact hψ
  · intro h
    exact ⟨e,he,χ,h,ha,hb,hc⟩

theorem sectionTuple_update (R : ReducedGraph 3 I) (e : Face 3 I)
    (χ : R.PairSample) (p : Face 2 I) (l : Fin 3)
    (hl : KGraph.faceTuple e.val e.property l = p) (v : Fin (R.size p)) :
    R.sectionTuple (Function.update χ p v) e =
      Function.update (R.sectionTuple χ e) l (hl.symm ▸ v) := by
  subst p
  funext j
  by_cases hj : j = l
  · subst j
    simp only [sectionTuple, Function.update_self]
  · have hp : KGraph.faceTuple e.val e.property j ≠
        KGraph.faceTuple e.val e.property l :=
      fun h => hj (KGraph.faceTuple_injective e.val e.property h)
    simp only [sectionTuple, Function.update_of_ne hj, Function.update_of_ne hp]

theorem mean_uniform_label_transport (R : ReducedGraph 3 I)
    {p q : Face 2 I} (h : p = q) (g : Fin (R.size q) → ℝ) :
    mean (uniformFinWeight (R.size p)) (fun v => g (h ▸ v)) =
      mean (uniformFinWeight (R.size q)) g := by
  cases h
  rfl

variable [Fintype I]

theorem pairEdge_completion_mean (R : ReducedGraph 3 I) (i j k : I)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (a b : R.PairSample) :
    ∃ e : Face 3 I, ∃ l : Fin 3, ∃ χ : R.PairSample,
      e.val = {i,j,k} ∧ (KGraph.faceTuple e.val e.property l).val = {j,k} ∧
      R.pairMatches χ a i j ∧ R.pairMatches χ b i k ∧
      event R.sampleWeight (fun c => R.pairEdge i j k a b c) =
        mean (uniformFinWeight (R.size (KGraph.faceTuple e.val e.property l)))
          (fun v => indicator (R.tuples e) (Function.update (R.sectionTuple χ e) l v)) := by
  let p := indexPair i j hij
  let q := indexPair i k hik
  let s := indexPair j k hjk
  let e := indexTriple i j k hij hik hjk
  have hqp : q ≠ p := (indexPair_ne_left i j k hij hik hjk).symm
  have hps : p ≠ s := by
    rw [show p = indexPair j i hij.symm from indexPair_swap i j hij]
    exact indexPair_ne_left j i k hij.symm hjk hik
  have hqs : q ≠ s := by
    rw [show q = indexPair k i hik.symm from indexPair_swap i k hik,
      show s = indexPair k j hjk.symm from indexPair_swap j k hjk]
    exact indexPair_ne_left k i j hik.symm hjk.symm hij
  let χ : R.PairSample := fun t => if t = p then a t else b t
  have hs : s.val ⊆ e.val := by
    intro x hx
    simp only [s, e, indexPair, indexTriple, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    tauto
  obtain ⟨l,hl⟩ := KGraph.faceTuple_surjective e.val e.property (by decide) s hs
  have hχa : R.pairMatches χ a i j := by
    rw [pairMatches_iff R χ a i j hij]
    change χ p = a p
    simp only [χ, ite_true]
  have hχb : R.pairMatches χ b i k := by
    rw [pairMatches_iff R χ b i k hik]
    change χ q = b q
    simp only [χ, ite_eq_right hqp]
  refine ⟨e,l,χ,rfl,congrArg Subtype.val hl,hχa,hχb,?_⟩
  have hedge (c : R.PairSample) : R.pairEdge i j k a b c ↔
      R.sectionTuple (Function.update χ s (c s)) e ∈ R.tuples e := by
    apply pairEdge_iff_of_matches R i j k a b c _ e rfl
    · rw [pairMatches_iff R _ a i j hij]
      change Function.update χ s (c s) p = a p
      simp only [Function.update_of_ne hps, χ, ite_true]
    · rw [pairMatches_iff R _ b i k hik]
      change Function.update χ s (c s) q = b q
      simp only [Function.update_of_ne hqs, χ, ite_eq_right hqp]
    · rw [pairMatches_iff R _ c j k hjk]
      exact Function.update_self _ _ _
  unfold event
  simp_rw [hedge, sectionTuple_update R e χ s l hl]
  simp only [indicator]
  rw [show R.sampleWeight = piWeight (fun t => uniformFinWeight (R.size t)) from rfl,
    mean_coordinate_lift (fun t => isProbabilityWeight_uniformFinWeight (R.size_pos t))
      s (fun v => if Function.update (R.sectionTuple χ e) l (hl.symm ▸ v) ∈ R.tuples e
        then (1 : ℝ) else 0)]
  convert R.mean_uniform_label_transport hl.symm
    (fun v => if Function.update (R.sectionTuple χ e) l v ∈ R.tuples e then (1 : ℝ) else 0) using 1
  apply congrArg (mean (uniformFinWeight (R.size (KGraph.faceTuple e.val e.property l))))
  funext v
  split_ifs <;> rfl

theorem CompletionDense.pairSystem {R : ReducedGraph 3 I} {d : ℝ}
    (h : R.CompletionDense d) : R.pairSystem.CompletionDense R.sampleWeight d := by
  intro i j k hij hik hjk a b
  obtain ⟨e,l,χ,_he,_hl,_ha,_hb,heq⟩ := R.pairEdge_completion_mean i j k hij hik hjk a b
  change d ≤ event R.sampleWeight (fun c => R.pairEdge i j k a b c)
  rw [heq]
  exact h e l (R.sectionTuple χ e)

end SingletonTransfer.ReducedGraph
