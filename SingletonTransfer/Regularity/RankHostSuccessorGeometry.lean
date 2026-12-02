module

public import SingletonTransfer.Regularity.RankHostHierarchyExtension
public import SingletonTransfer.Regularity.HostHierarchyConstruction
public import SingletonTransfer.Regularity.RankTwoReducedPartition

/-!
# The same completed hierarchy as the next actual host geometry

Completion changes neither the retained class system nor its original-host
embedding. The complete successor hierarchy is packaged with a trivial
outside label. Its whole-profile source decoder reads exactly the preserved
boundary and new label of the same actual assignment.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open scoped BigOperators
open ComplexPartition VertexRefinement

universe u v z

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v}

/-- Package a completed successor hierarchy on precisely the same
retained classes and original-host embedding. -/
def successorGeometry (S : RankHostGeometry.{u, v} r Host) (M : ℕ) (hM : 0 < M)
    (R : Labeling S.Vertex (r + 2) (successorRankAlphabet r S.alphabet M)) :
    RankHostGeometry.{u, v} (r + 1) Host where
  Index := S.Index
  Vertex := S.Vertex
  order := S.order
  order_pos := S.order_pos
  index_pos := S.index_pos
  class_card := S.class_card
  alphabet := successorRankAlphabet r S.alphabet M
  alphabet_pos := successorRankAlphabet_positive r S.alphabet hM S.alphabet_pos
  alphabet_normalized := successorRankAlphabet_normalized r S.alphabet M S.alphabet_normalized
  hierarchy := R
  embedding := S.embedding
  Outside := Unit
  outside := fun _ => ()

/-- The successor adds only its new alphabet to the previous numerical bound. -/
theorem complexity_successorGeometry_le
    (S : RankHostGeometry.{u, v} r Host) (M : ℕ) (hM : 0 < M)
    (R : Labeling S.Vertex (r + 2) (successorRankAlphabet r S.alphabet M)) :
    (S.successorGeometry M hM R).complexity ≤ max S.complexity M := by
  change max (Fintype.card S.Index)
    (max (Fintype.card Unit) ((Finset.Icc 2 (r + 2)).sup (successorRankAlphabet r S.alphabet M))) ≤ _
  refine max_le (S.index_card_le_complexity.trans (Nat.le_max_left _ _)) (max_le ?_ ?_)
  · rw [Fintype.card_unit]
    exact S.complexity_pos.trans_le (Nat.le_max_left _ _)
  · apply Finset.sup_le
    intro j hj
    by_cases htop : j = r + 2
    · simpa only [htop, successorRankAlphabet_top] using (Nat.le_max_right S.complexity M)
    · have hjold : j ≤ r + 1 := by have := (Finset.mem_Icc.mp hj).2; omega
      rw [successorRankAlphabet_old r S.alphabet M hjold]
      exact (S.alphabet_le_complexity j).trans (Nat.le_max_left _ _)

theorem CapturesRoot.successorGeometry {S : RankHostGeometry.{u, v} r Host}
    (M : ℕ) (hM : 0 < M)
    (R : Labeling S.Vertex (r + 2) (successorRankAlphabet r S.alphabet M))
    {C : Type z} {f : Host → C} (h : S.CapturesRoot f) :
    (S.successorGeometry M hM R).CapturesRoot f := h

variable [Fintype Host] [DecidableEq Host]

omit [DecidableEq Host] in
theorem DiscardBudget.successorGeometry {S : RankHostGeometry.{u, v} r Host}
    (M : ℕ) (hM : 0 < M)
    (R : Labeling S.Vertex (r + 2) (successorRankAlphabet r S.alphabet M))
    {ρ : ℝ} (h : S.DiscardBudget ρ) : (S.successorGeometry M hM R).DiscardBudget ρ := h

/-- The completed same hierarchy is a good successor geometry and decodes
the source from its whole actual local profiles. No parent coordinate or
retained vertex is changed by this packaging step. -/
theorem RankApproximation.exists_successor_hierarchy
    {S : RankHostGeometry.{u, v} r Host} {c M q : ℕ} {H : Finset Host → Fin c}
    {δ : ℕ → ℝ} {σ ν : ℝ}
    (h : S.RankApproximation H M q δ σ ν) (hM : 0 < M) (hσ : σ < 1) :
    ∃ R : Labeling S.Vertex (r + 2) (successorRankAlphabet r S.alphabet M),
      R.truncate (Nat.le_succ (r + 1)) = S.hierarchy.prepareSuccessor M ∧
      (S.successorGeometry M hM R).Good q δ σ ∧
      (S.successorGeometry M hM R).DecodedSourceApproximation H ν := by
  obtain ⟨R, decode, H', htrunc, hreg, heq, happ, hbalance, hfull, hdecode, hout, hedit⟩ := h
  let instSuccessorVertexNonempty : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  have htop : ∀ e j, (labelCell (R.topLabel e) j).Nonempty := by
    intro e j
    obtain ⟨x, hx⟩ := hbalance.topLabel_surjective hσ e j
    exact ⟨x, (mem_labelCell _ _ _).mpr hx⟩
  refine ⟨R, htrunc, ⟨hreg, heq, happ, hbalance, hfull, htop⟩,
    fullProfileSourceDecoder decode, H', ?_, hout, hedit⟩
  intro e x
  exact (hdecode e x).trans
    (fullProfileSourceDecoder_ofAssignment (S.hierarchy.prepareSuccessor M)
      R htrunc decode e x).symm

end SingletonTransfer.Regularity.RankHostGeometry
