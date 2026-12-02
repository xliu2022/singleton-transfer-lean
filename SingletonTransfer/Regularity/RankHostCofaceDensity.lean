module

public import SingletonTransfer.Regularity.RankHostSetCounts
public import SingletonTransfer.Regularity.CofaceAssignmentCounts
public import SingletonTransfer.Regularity.FaceTestCount

/-! # Actual original-host test density averaged over retained class cofaces -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RankHostGeometry

open Finset LocalVertices VertexRefinement TestSystem
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {r : ℕ} {Host : Type v} [Fintype Host] [DecidableEq Host]

def crossingCount (S : RankHostGeometry.{u, v} r Host) (G : KGraph (r + 2) Host)
    (X : Finset S.Index) : ℕ :=
  (univ.filter fun x : LocalVertices S.Vertex X => (toEdge x).image S.embedding ∈ G.edges).card

def crossingDensity (S : RankHostGeometry.{u, v} r Host) (G : KGraph (r + 2) Host)
    (X : Finset S.Index) : ℝ :=
  (S.crossingCount G X : ℝ) / (S.order : ℝ) ^ (r + 2)

theorem sum_class_neighbors_eq_crossingCount (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (e : Face (r + 1) S.Index)
    (i : S.Index) (hi : i ∉ e.val) :
    (∑ x : LocalVertices S.Vertex e.val,
      S.classIntersectionCount (G.neighbors ((toEdge x).image S.embedding)) i) =
      S.crossingCount G (insert i e.val) := by
  rw [crossingCount, ← coface_pair_count G S.embedding e i hi]
  simp only [classIntersectionCount, KGraph.mem_neighbors, card_filter, Fintype.sum_prod_type]

theorem sum_codegrees_le_crossingCounts (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) (e : Face (r + 1) S.Index) :
    (∑ x : LocalVertices S.Vertex e.val, G.codegree ((toEdge x).image S.embedding)) ≤
      S.order ^ (r + 1) * ((embeddingDiscard S.embedding).card + (r + 1) * S.order) +
        ∑ i ∈ univ \ e.val, S.crossingCount G (insert i e.val) := by
  have h := sum_le_sum (fun x (_ : x ∈ (univ : Finset (LocalVertices S.Vertex e.val))) =>
    S.card_le_discard_add_prefix_and_cofaces (G.neighbors ((toEdge x).image S.embedding)) e.val)
  have hswap :
      (∑ x : LocalVertices S.Vertex e.val, ∑ i ∈ univ \ e.val,
        S.classIntersectionCount (G.neighbors ((toEdge x).image S.embedding)) i) =
      ∑ i ∈ univ \ e.val, S.crossingCount G (insert i e.val) := by
    rw [sum_comm]
    apply sum_congr rfl
    intro i hi
    exact S.sum_class_neighbors_eq_crossingCount G e i (mem_sdiff.mp hi).2
  simp only [sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, Nat.cast_id] at h
  rw [hswap, LocalVertices.card_eq_pow S.class_card, e.property] at h
  simpa only [KGraph.codegree, mul_add] using h

theorem originalHost_coface_count_lower (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) {tests : TestSystem (r + 2)} {d η : ℝ}
    (hG : G.TestDense tests d η) (f : Fin (r + 2))
    (hf : Avoids tests f) (hc : CoversOthers tests f) (e : Face (r + 1) S.Index) :
    d * (Fintype.card Host : ℝ) * (S.order : ℝ) ^ (r + 1) -
        η * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      (S.order : ℝ) ^ (r + 1) *
          ((embeddingDiscard S.embedding).card + (r + 1 : ℕ) * (S.order : ℝ)) +
        ∑ i ∈ univ \ e.val, (S.crossingCount G (insert i e.val) : ℝ) := by
  have hl := originalHost_prefix_completion_count_of_equal_classes
    G hG f hf hc S.embedding S.class_card e
  have hu := S.sum_codegrees_le_crossingCounts G e
  have hu' : (∑ x : LocalVertices S.Vertex e.val,
      (G.codegree ((toEdge x).image S.embedding) : ℝ)) ≤
      (S.order : ℝ) ^ (r + 1) *
          ((embeddingDiscard S.embedding).card + (r + 1 : ℕ) * (S.order : ℝ)) +
        ∑ i ∈ univ \ e.val, (S.crossingCount G (insert i e.val) : ℝ) := by
    exact_mod_cast hu
  exact hl.trans hu'

theorem originalHost_coface_density_sum_lower (S : RankHostGeometry.{u, v} r Host)
    (G : KGraph (r + 2) Host) {tests : TestSystem (r + 2)} {d η ρ κ : ℝ}
    (hG : G.TestDense tests d η) (f : Fin (r + 2))
    (hf : Avoids tests f) (hc : CoversOthers tests f)
    (hρ : S.DiscardBudget ρ) (hρd : ρ ≤ d)
    (herror : η * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      κ * Fintype.card S.Index * (S.order : ℝ) ^ (r + 2))
    (e : Face (r + 1) S.Index) :
    (d - ρ - κ) * Fintype.card S.Index - (r + 1 : ℕ) ≤
      ∑ i ∈ univ \ e.val, S.crossingDensity G (insert i e.val) := by
  have hraw := S.originalHost_coface_count_lower G hG f hf hc e
  have hm : (0 : ℝ) < S.order := Nat.cast_pos.mpr S.order_pos
  have hmp : (0 : ℝ) < (S.order : ℝ) ^ (r + 1) := pow_pos hm _
  have hmp' : (0 : ℝ) < (S.order : ℝ) ^ (r + 2) := pow_pos hm _
  have hret : (Fintype.card S.Index : ℝ) * S.order ≤ Fintype.card Host := by
    exact_mod_cast S.total_card ▸
      Fintype.card_le_of_injective S.embedding S.embedding.injective
  have hret' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hret (sub_nonneg.mpr hρd)) hmp.le
  change ((embeddingDiscard S.embedding).card : ℝ) ≤ ρ * Fintype.card Host at hρ
  have hdiscard := mul_le_mul_of_nonneg_left hρ hmp.le
  have hpow : (S.order : ℝ) ^ (r + 2) = (S.order : ℝ) ^ (r + 1) * S.order := by
    simpa only [Nat.add_assoc] using pow_succ (S.order : ℝ) (r + 1)
  simp only [crossingDensity, ← sum_div]
  apply (le_div_iff₀ hmp').mpr
  rw [hpow] at herror ⊢
  nlinarith

end SingletonTransfer.Regularity.RankHostGeometry
