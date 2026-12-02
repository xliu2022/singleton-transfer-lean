module

public import SingletonTransfer.Cherry.K5PairSystem
public import SingletonTransfer.Cherry.ReducedTensorModel

/-! The symmetric incidence system reads the actual reduced pair labels. -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Cherry

universe u
attribute [local instance] Classical.propDecidable

theorem pair_subset_triple_cases {I : Type u} [DecidableEq I]
    (p : Face 2 I) (i j k : I) (hp : p.val ⊆ {i,j,k}) :
    p.val = {i,j} ∨ p.val = {i,k} ∨ p.val = {j,k} := by
  obtain ⟨a,b,hab,hpab⟩ := Finset.card_eq_two.mp p.property
  have ha : a = i ∨ a = j ∨ a = k := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      hp (hpab ▸ Finset.mem_insert_self a {b})
  have hb : b = i ∨ b = j ∨ b = k := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      hp (hpab ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
    simp_all only [ne_eq, not_true_eq_false, Finset.pair_comm, or_true, true_or]

theorem exists_ordered_triple {I : Type u} [LinearOrder I]
    (e : Finset I) (he : e.card = 3) :
    ∃ i j k, i < j ∧ j < k ∧ e = {i,j,k} := by
  obtain ⟨i,j,k,hij,hik,hjk,rfl⟩ := Finset.card_eq_three.mp he
  rcases lt_or_gt_of_ne hij with hij | hji
  · rcases lt_or_gt_of_ne hjk with hjk | hkj
    · exact ⟨i,j,k,hij,hjk,rfl⟩
    · rcases lt_or_gt_of_ne hik with hik | hki
      · exact ⟨i,k,j,hik,hkj, by ext x; simp only [Finset.mem_insert,
          Finset.mem_singleton]; tauto⟩
      · exact ⟨k,i,j,hki,hij, by ext x; simp only [Finset.mem_insert,
          Finset.mem_singleton]; tauto⟩
  · rcases lt_or_gt_of_ne hik with hik | hki
    · exact ⟨j,i,k,hji,hik, by ext x; simp only [Finset.mem_insert,
        Finset.mem_singleton]; tauto⟩
    · rcases lt_or_gt_of_ne hjk with hjk | hkj
      · exact ⟨j,k,i,hjk,hki, by ext x; simp only [Finset.mem_insert,
          Finset.mem_singleton]; tauto⟩
      · exact ⟨k,j,i,hkj,hji, by ext x; simp only [Finset.mem_insert,
          Finset.mem_singleton]; tauto⟩

theorem ordered_pair_unique {I : Type u} [LinearOrder I]
    {i j k l : I} (hij : i < j) (hkl : k < l)
    (h : ({i,j} : Finset I) = {k,l}) : i = k ∧ j = l := by
  have hi : i = k ∨ i = l := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (show i ∈ ({k,l} : Finset I) by rw [← h]; exact Finset.mem_insert_self i {j})
  have hj : j = k ∨ j = l := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using
      (show j ∈ ({k,l} : Finset I) by
        rw [← h]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self j))
  rcases hi with rfl | rfl <;> rcases hj with rfl | rfl
  · exact (lt_irrefl _ hij).elim
  · exact ⟨rfl,rfl⟩
  · exact (lt_asymm hij hkl).elim
  · exact (lt_irrefl _ hij).elim

end SingletonTransfer.Cherry

namespace SingletonTransfer.ReducedGraph

open Cherry

universe u
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I]

def pairMatches (R : ReducedGraph 3 I) (χ x : R.PairSample) (i j : I) : Prop :=
  ∀ p : Face 2 I, p.val = {i,j} → χ p = x p

theorem pairMatches_swap (R : ReducedGraph 3 I) (χ x : R.PairSample) (i j : I) :
    R.pairMatches χ x i j ↔ R.pairMatches χ x j i := by
  simp only [pairMatches, Finset.pair_comm]

def pairEdge (R : ReducedGraph 3 I) (i j k : I) (a b c : R.PairSample) : Prop :=
  ∃ e : Face 3 I, e.val = {i,j,k} ∧ ∃ χ : R.PairSample,
    R.sectionTuple χ e ∈ R.tuples e ∧
      R.pairMatches χ a i j ∧ R.pairMatches χ b i k ∧ R.pairMatches χ c j k

theorem pairEdge_swap (R : ReducedGraph 3 I) (i j k : I) (a b c : R.PairSample) :
    R.pairEdge i j k a b c ↔ R.pairEdge j i k a c b := by
  have heq : ({i,j,k} : Finset I) = {j,i,k} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton, or_left_comm]
  simp only [pairEdge, ← heq, ← R.pairMatches_swap _ a j i]
  constructor
  · rintro ⟨e,he,χ,hχ,ha,hb,hc⟩
    exact ⟨e,he,χ,hχ,ha,hc,hb⟩
  · rintro ⟨e,he,χ,hχ,ha,hc,hb⟩
    exact ⟨e,he,χ,hχ,ha,hb,hc⟩

theorem pairEdge_cycle (R : ReducedGraph 3 I) (i j k : I) (a b c : R.PairSample) :
    R.pairEdge i j k a b c ↔ R.pairEdge j k i c a b := by
  have heq : ({i,j,k} : Finset I) = {j,k,i} := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
  simp only [pairEdge, ← heq]
  constructor
  · rintro ⟨e,he,χ,hχ,ha,hb,hc⟩
    exact ⟨e,he,χ,hχ,hc,(R.pairMatches_swap χ a i j).mp ha,
      (R.pairMatches_swap χ b i k).mp hb⟩
  · rintro ⟨e,he,χ,hχ,hc,ha,hb⟩
    exact ⟨e,he,χ,hχ,(R.pairMatches_swap χ a i j).mpr ha,
      (R.pairMatches_swap χ b i k).mpr hb,hc⟩

def pairSystem (R : ReducedGraph 3 I) : PairSystem I R.PairSample where
  Edge := R.pairEdge
  swap := R.pairEdge_swap
  cycle := R.pairEdge_cycle

/-- A witness on the common sample space still specifies actual reduced labels. -/
theorem embedding_cliqueFive_of_pairSystemWitness (R : ReducedGraph 3 I)
    (w : R.pairSystem.FiveWitness) : Nonempty (Embedding KGraph.cliqueFive R) := by
  let χ : R.PairSample := fun p =>
    if h : ∃ u : Fin 5 × Fin 5, u.1 < u.2 ∧ p.val = {w.index u.1,w.index u.2} then
      w.colour h.choose.1 h.choose.2 p else R.defaultSection p
  have hχ (i j : Fin 5) (hij : i < j) (p : Face 2 I)
      (hp : p.val = {w.index i,w.index j}) : χ p = w.colour i j p := by
    have h : ∃ u : Fin 5 × Fin 5, u.1 < u.2 ∧ p.val = {w.index u.1,w.index u.2} :=
      ⟨(i,j),hij,hp⟩
    have hm : ({h.choose.1,h.choose.2} : Finset (Fin 5)).map w.index =
        ({i,j} : Finset (Fin 5)).map w.index := by
      simpa only [Finset.map_insert, Finset.map_singleton] using
        h.choose_spec.2.symm.trans hp
    have hs := Finset.map_injective w.index hm
    have hu := ordered_pair_unique h.choose_spec.1 hij (by
      ext v
      simpa only [Finset.mem_insert, Finset.mem_singleton] using Finset.ext_iff.mp hs v)
    dsimp only [χ]
    rw [dite_eq_left h,hu.1,hu.2]
  refine ⟨⟨w.index,χ,?_⟩⟩
  intro e he
  obtain ⟨i,j,k,hij,hjk,heq⟩ := exists_ordered_triple e (KGraph.cliqueFive.uniform e he)
  obtain ⟨b,hb,ψ,hψ,hijψ,hikψ,hjkψ⟩ := w.edge i j k hij hjk
  have htarget : Face.map w.index ⟨e,KGraph.cliqueFive.uniform e he⟩ = b := by
    apply Subtype.ext
    simp only [Face.map_val,heq,Finset.map_insert,Finset.map_singleton,hb]
  rw [htarget]
  have hequal : R.sectionTuple χ b = R.sectionTuple ψ b := by
    funext l
    let p := KGraph.faceTuple b.val b.property l
    have hp : p.val ⊆ {w.index i,w.index j,w.index k} :=
      hb ▸ KGraph.faceTuple_subset b.val b.property l
    rcases pair_subset_triple_cases p (w.index i) (w.index j) (w.index k) hp with h | h | h
    · exact (hχ i j hij p h).trans (hijψ p h).symm
    · exact (hχ i k (hij.trans hjk) p h).trans (hikψ p h).symm
    · exact (hχ j k hjk p h).trans (hjkψ p h).symm
  rw [hequal]
  exact hψ

end SingletonTransfer.ReducedGraph
