module

public import SingletonTransfer.Regularity.RankHostCapturedSets
public import SingletonTransfer.Regularity.PartiteEmbedding
public import SingletonTransfer.Hypergraph.GeneralCodegree

/-! # Original-host density on a rectangle of all tested prefix coordinates

Every test system covering exactly the nonfree positions can prescribe
the actual vertex class at each such position. The resulting domain has
one genuinely free original-host coordinate. Its edge count is exactly
the sum of the actual neighborhood sizes of the crossing prefixes.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

open Finset TestSystem
open scoped BigOperators

universe u v w

attribute [local instance] Classical.propDecidable

variable {s : ℕ} {I : Type u} [DecidableEq I] {V : I → Type v}
  [∀ i, Fintype (V i)] {Host : Type w} [Fintype Host] [DecidableEq Host]

def prefixClassAssignment (emb : Sigma V ↪ Host) {f : Fin (s + 1)}
    {e : Face s I} (enum : OtherPositions f ≃ e.val)
    (x : LocalVertices V e.val) : OtherPositions f → Host :=
  fun i => emb ⟨(enum i).val, x (enum i)⟩

omit [DecidableEq I] [∀ i, Fintype (V i)] [Fintype Host] [DecidableEq Host] in
theorem prefixClassAssignment_injective (emb : Sigma V ↪ Host) {f : Fin (s + 1)}
    {e : Face s I} (enum : OtherPositions f ≃ e.val) :
    Function.Injective (prefixClassAssignment emb enum) := by
  intro x y hxy
  funext i
  obtain ⟨j, rfl⟩ := enum.surjective i
  exact eq_of_heq (Sigma.mk.inj_iff.mp (emb.injective (congrFun hxy j))).2

omit [DecidableEq I] [∀ i, Fintype (V i)] [Fintype Host] in
theorem prefixEdge_prefixClassAssignment (emb : Sigma V ↪ Host) {f : Fin (s + 1)}
    {e : Face s I} (enum : OtherPositions f ≃ e.val) (x : LocalVertices V e.val) :
    KGraph.prefixEdge f (prefixClassAssignment emb enum x) = (toEdge x).image emb := by
  ext z
  simp only [KGraph.prefixEdge, toEdge, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    exact ⟨⟨(enum i).val, x (enum i)⟩, ⟨enum i, rfl⟩, rfl⟩
  · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
    obtain ⟨j, rfl⟩ := enum.surjective i
    exact ⟨j, rfl⟩

def prefixClassTests (emb : Sigma V ↪ Host) (S : TestSystem (s + 1))
    (f : Fin (s + 1)) (hf : Avoids S f) {e : Face s I}
    (enum : OtherPositions f ≃ e.val) : Relations S Host := fun U =>
  univ.filter fun x => ∀ i : U.val,
    ∃ y : V (enum ⟨i.val, fun h => hf U.val U.property (h ▸ i.property)⟩).val,
      emb ⟨(enum ⟨i.val, fun h => hf U.val U.property (h ▸ i.property)⟩).val, y⟩ = x i

theorem prefixDomain_prefixClassTests (emb : Sigma V ↪ Host)
    (S : TestSystem (s + 1)) (f : Fin (s + 1)) (hf : Avoids S f)
    (hc : CoversOthers S f) {e : Face s I} (enum : OtherPositions f ≃ e.val) :
    prefixDomain S (prefixClassTests emb S f hf enum) f hf =
      (univ : Finset (LocalVertices V e.val)).image (prefixClassAssignment emb enum) := by
  have hmem (x : OtherPositions f → Host) :
      x ∈ prefixDomain S (prefixClassTests emb S f hf enum) f hf ↔
        ∀ i, ∃ y : V (enum i).val, emb ⟨(enum i).val, y⟩ = x i := by
    rw [mem_prefixDomain]
    constructor
    · intro hx i
      obtain ⟨U, hU, hi⟩ := hc i
      exact (mem_filter.mp (hx ⟨U, hU⟩)).2 ⟨i.val, hi⟩
    · intro hx U
      exact mem_filter.mpr ⟨mem_univ _, fun i => hx
        ⟨i.val, fun h => hf U.val U.property (h ▸ i.property)⟩⟩
  ext x
  rw [hmem, mem_image]
  constructor
  · intro hx
    have hy (i : e.val) : ∃ y : V i.val, emb ⟨i.val, y⟩ = x (enum.symm i) := by
      obtain ⟨j, rfl⟩ := enum.surjective i
      simpa only [Equiv.symm_apply_apply] using hx j
    choose y hy using hy
    refine ⟨y, mem_univ _, ?_⟩
    funext i
    simpa only [prefixClassAssignment, Equiv.symm_apply_apply] using hy (enum i)
  · rintro ⟨y, _, rfl⟩ i
    exact ⟨y (enum i), rfl⟩

theorem originalHost_prefix_completion_count (G : KGraph (s + 1) Host)
    {S : TestSystem (s + 1)} {d η : ℝ} (hG : G.TestDense S d η)
    (f : Fin (s + 1)) (hf : Avoids S f) (hc : CoversOthers S f)
    (emb : Sigma V ↪ Host) (e : Face s I) :
    d * (Fintype.card Host : ℝ) * Fintype.card (LocalVertices V e.val) -
        η * (Fintype.card Host : ℝ) ^ (s + 1) ≤
      ∑ x : LocalVertices V e.val, (G.codegree ((toEdge x).image emb) : ℝ) := by
  let enum : OtherPositions f ≃ e.val := Fintype.equivOfCardEq (by
    rw [card_otherPositions, Fintype.card_coe, e.property]
    omega)
  let Q := prefixClassTests emb S f hf enum
  have hp := prefixDomain_prefixClassTests emb S f hf hc enum
  have hcard : (domain S Q).card =
      Fintype.card Host * Fintype.card (LocalVertices V e.val) := by
    rw [card_domain_eq Q f hf, hp, card_image_of_injective _
      (prefixClassAssignment_injective emb enum), card_univ]
  have hcount : edgeCount G S Q =
      ∑ x : LocalVertices V e.val, G.codegree ((toEdge x).image emb) := by
    rw [G.edgeCount_eq_sum_completions Q f hf, hp, sum_image]
    · apply sum_congr rfl
      intro x _
      rw [G.completions_eq_neighbors, prefixEdge_prefixClassAssignment]
      rfl
    · intro x _ y _ hxy
      exact prefixClassAssignment_injective emb enum hxy
  have h := hG Q
  rw [hcard, hcount, Nat.cast_mul, Nat.cast_sum] at h
  simpa only [mul_assoc] using h

theorem originalHost_prefix_completion_count_of_equal_classes (G : KGraph (s + 1) Host)
    {S : TestSystem (s + 1)} {d η : ℝ} (hG : G.TestDense S d η)
    (f : Fin (s + 1)) (hf : Avoids S f) (hc : CoversOthers S f)
    (emb : Sigma V ↪ Host) {m : ℕ} (hsize : ∀ i, Fintype.card (V i) = m)
    (e : Face s I) :
    d * (Fintype.card Host : ℝ) * (m : ℝ) ^ s -
        η * (Fintype.card Host : ℝ) ^ (s + 1) ≤
      ∑ x : LocalVertices V e.val, (G.codegree ((toEdge x).image emb) : ℝ) := by
  have hcard : Fintype.card (LocalVertices V e.val) = m ^ s := by
    change Fintype.card (∀ i : e.val, V i.val) = m ^ s
    rw [Fintype.card_pi]
    simp only [hsize, prod_const, card_univ, Fintype.card_coe, e.property]
  simpa only [hcard, Nat.cast_pow] using
    originalHost_prefix_completion_count G hG f hf hc emb e

end SingletonTransfer.Regularity.LocalVertices
