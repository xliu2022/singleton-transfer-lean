module

public import SingletonTransfer.Structure.FiniteVertexDeletion
public import SingletonTransfer.Structure.GraphTriangleCoreBounds

/-!
# Actual bad-edge counts from exceptional vertices and missing pairs

Every unordered triple charged to an ordered pair is one of that pair's
actual completions.  Consequently `b` exceptional ordered pairs cover at
most `b * n` triples.  An exceptional vertex set of size `s` covers at most
`s * n^2` triples.  The combined bound applies directly to the edges outside
any actual target graph; no numerical bad-edge bound is assumed.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [DecidableEq V]

/-- Actual edges containing at least one of the prescribed ordered pairs.
Only pairs of distinct vertices count. -/
def edgesMeetingPairs (G : KGraph k V) (B : Finset (V × V)) : Finset (Finset V) :=
  G.edges.filter (fun e => ∃ p ∈ B, p ∈ e.offDiag)

@[simp] theorem mem_edgesMeetingPairs (G : KGraph k V) (B : Finset (V × V))
    (e : Finset V) :
    e ∈ G.edgesMeetingPairs B ↔ e ∈ G.edges ∧
      ∃ p ∈ B, p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2 := by
  simp only [edgesMeetingPairs, Finset.mem_filter, Finset.mem_offDiag]

theorem edgesMeetingPairs_eq_biUnion (G : KGraph k V) (B : Finset (V × V)) :
    G.edgesMeetingPairs B = B.biUnion (fun p => G.pairEdges p.1 p.2) := by
  ext e
  simp only [mem_edgesMeetingPairs, Finset.mem_biUnion, mem_pairEdges]
  constructor
  · rintro ⟨he, p, hp, hpx, hpy, hne⟩
    exact ⟨p, hp, he, hpx, hpy, hne⟩
  · rintro ⟨p, hp, he, hpx, hpy, hne⟩
    exact ⟨he, p, hp, hpx, hpy, hne⟩

/-- Actual edges meeting a prescribed exceptional vertex set. -/
def edgesMeetingVertices (G : KGraph k V) (S : Finset V) : Finset (Finset V) :=
  G.edges.filter (fun e => ∃ x ∈ S, x ∈ e)

@[simp] theorem mem_edgesMeetingVertices (G : KGraph k V) (S : Finset V)
    (e : Finset V) :
    e ∈ G.edgesMeetingVertices S ↔ e ∈ G.edges ∧ ∃ x ∈ S, x ∈ e := by
  simp only [edgesMeetingVertices, Finset.mem_filter]

theorem edgesMeetingVertices_eq_biUnion (G : KGraph k V) (S : Finset V) :
    G.edgesMeetingVertices S = S.biUnion G.vertexEdges := by
  ext e
  simp only [mem_edgesMeetingVertices, Finset.mem_biUnion, mem_vertexEdges]
  constructor
  · rintro ⟨he, x, hx, hxe⟩
    exact ⟨x, hx, he, hxe⟩
  · rintro ⟨x, hx, he, hxe⟩
    exact ⟨he, x, hx, hxe⟩

variable [Fintype V]

theorem card_edgesMeetingPairs_le (G : KGraph k V) (B : Finset (V × V)) :
    (G.edgesMeetingPairs B).card ≤ B.card * (Fintype.card V).choose (k - 2) := by
  rw [edgesMeetingPairs_eq_biUnion]
  calc
    _ ≤ ∑ p ∈ B, (G.pairEdges p.1 p.2).card := Finset.card_biUnion_le
    _ ≤ ∑ _p ∈ B, (Fintype.card V).choose (k - 2) :=
      Finset.sum_le_sum fun p _ => G.pairCodegree_le_choose p.1 p.2
    _ = _ := by simp

theorem card_triplesMeetingPairs_le (G : KGraph 3 V) (B : Finset (V × V)) :
    (G.edgesMeetingPairs B).card ≤ B.card * Fintype.card V := by
  simpa using G.card_edgesMeetingPairs_le B

theorem card_triplesMeetingVertices_le (G : KGraph 3 V) (S : Finset V) :
    (G.edgesMeetingVertices S).card ≤ S.card * (Fintype.card V)^2 := by
  rw [edgesMeetingVertices_eq_biUnion]
  calc
    _ ≤ ∑ x ∈ S, (G.vertexEdges x).card := Finset.card_biUnion_le
    _ ≤ ∑ _x ∈ S, (Fintype.card V)^2 :=
      Finset.sum_le_sum fun x _ => G.vertexDegree_triple_le_square x
    _ = _ := by simp

/-- A pointwise charge of genuine bad triples to vertices or ordered pairs
gives the required finite count, without choosing any charge map. -/
theorem card_triples_le_of_vertex_pair_cover (G : KGraph 3 V)
    (E : Finset (Finset V)) (hE : E ⊆ G.edges) (S : Finset V) (B : Finset (V × V))
    (hcover : ∀ e ∈ E, (∃ x ∈ S, x ∈ e) ∨
      ∃ p ∈ B, p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2) :
    E.card ≤ S.card * (Fintype.card V)^2 + B.card * Fintype.card V := by
  have hsub : E ⊆ G.edgesMeetingVertices S ∪ G.edgesMeetingPairs B := by
    intro e he
    rcases hcover e he with hs | hb
    · exact Finset.mem_union_left _ ((mem_edgesMeetingVertices G S e).mpr ⟨hE he, hs⟩)
    · exact Finset.mem_union_right _ ((mem_edgesMeetingPairs G B e).mpr ⟨hE he, hb⟩)
  exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add (G.card_triplesMeetingVertices_le S) (G.card_triplesMeetingPairs_le B)))

/-- Direct interface for the actual edges excluded by a proposed target. -/
theorem card_edges_sdiff_le_of_vertex_pair_cover (G T : KGraph 3 V)
    (S : Finset V) (B : Finset (V × V))
    (hcover : ∀ e ∈ G.edges, e ∉ T.edges → (∃ x ∈ S, x ∈ e) ∨
      ∃ p ∈ B, p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2) :
    (G.edges \ T.edges).card ≤
      S.card * (Fintype.card V)^2 + B.card * Fintype.card V :=
  G.card_triples_le_of_vertex_pair_cover _ Finset.sdiff_subset S B
    (fun e he => hcover e (Finset.mem_sdiff.mp he).1 (Finset.mem_sdiff.mp he).2)

/-- The real normalized bound uses the original ambient order. -/
theorem normalized_edges_sdiff_le_of_vertex_pair_cover (G T : KGraph 3 V)
    (hN : 0 < Fintype.card V) (S : Finset V) (B : Finset (V × V))
    (hcover : ∀ e ∈ G.edges, e ∉ T.edges → (∃ x ∈ S, x ∈ e) ∨
      ∃ p ∈ B, p.1 ∈ e ∧ p.2 ∈ e ∧ p.1 ≠ p.2) :
    ((G.edges \ T.edges).card : ℝ) / (Fintype.card V : ℝ)^3 ≤
      (S.card : ℝ) / Fintype.card V + (B.card : ℝ) / (Fintype.card V : ℝ)^2 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hc : ((G.edges \ T.edges).card : ℝ) ≤
      (S.card : ℝ) * (Fintype.card V : ℝ)^2 + (B.card : ℝ) * Fintype.card V := by
    exact_mod_cast G.card_edges_sdiff_le_of_vertex_pair_cover T S B hcover
  calc
    _ ≤ ((S.card : ℝ) * (Fintype.card V : ℝ)^2 +
        (B.card : ℝ) * Fintype.card V) / (Fintype.card V : ℝ)^3 :=
      div_le_div_of_nonneg_right hc (by positivity)
    _ = _ := by field_simp

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open SimpleGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- Genuine ordered nonedges from `S` to `T`, including a diagonal only
when the two prescribed sets themselves overlap. -/
def missingOrderedPairs (S T : Finset V) : Finset (V × V) :=
  (S ×ˢ T).filter (fun p => ¬ G.Adj p.1 p.2)

omit [Fintype V] [DecidableEq V] in
@[simp] theorem mem_missingOrderedPairs (S T : Finset V) (p : V × V) :
    p ∈ missingOrderedPairs G S T ↔ p.1 ∈ S ∧ p.2 ∈ T ∧ ¬ G.Adj p.1 p.2 := by
  simp only [missingOrderedPairs, Finset.mem_filter, Finset.mem_product]
  tauto

theorem card_missingOrderedPairs (S T : Finset V) :
    (missingOrderedPairs G S T).card = ∑ x ∈ S, (T \ G.neighborFinset x).card := by
  simp only [missingOrderedPairs, Finset.card_eq_sum_ones, Finset.sum_filter,
    Finset.sum_product]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Finset.sum_filter]
  congr 1
  ext y
  simp

theorem card_missingOrderedPairs_le (S T : Finset V) {b : ℝ}
    (hb : ∀ x ∈ S, ((T \ G.neighborFinset x).card : ℝ) ≤ b) :
    ((missingOrderedPairs G S T).card : ℝ) ≤ (S.card : ℝ) * b := by
  rw [card_missingOrderedPairs, Nat.cast_sum]
  calc
    _ ≤ ∑ _x ∈ S, b := Finset.sum_le_sum fun x hx => hb x hx
    _ = _ := by simp

omit [Fintype V] [DecidableEq V] in
theorem missingOrderedPairs_ne {S T : Finset V} (hd : Disjoint S T)
    {p : V × V} (hp : p ∈ missingOrderedPairs G S T) : p.1 ≠ p.2 := by
  obtain ⟨hx, hy, _⟩ := (mem_missingOrderedPairs G S T p).mp hp
  intro he
  exact Finset.disjoint_left.mp hd hx (he ▸ hy)

/-- The actual missing pairs out of any portion of one triangle core are
controlled by the proved minimum-degree bound. -/
theorem triangleCore_missingOrderedPairs_le (h4 : G.CliqueFree 4) {b c : V}
    (hbc : G.Adj b c) {S T : Finset V} (hS : S ⊆ triangleCoreAt G b c)
    (hT : Disjoint T (triangleCoreAt G b c)) {ε : ℝ}
    (hdeg : ∀ x, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree x) :
    ((missingOrderedPairs G S T).card : ℝ) ≤
      (S.card : ℝ) * (3 * ε * Fintype.card V) := by
  apply card_missingOrderedPairs_le
  intro x hx
  exact triangleCoreAt_few_nonNeighbors_in_disjoint_set G h4 hbc (hS hx) hT hdeg

/-- A uniform ambient-order form for the missing-pair budget. -/
theorem triangleCore_missingOrderedPairs_le_square (h4 : G.CliqueFree 4) {b c : V}
    (hbc : G.Adj b c) {S T : Finset V} (hS : S ⊆ triangleCoreAt G b c)
    (hT : Disjoint T (triangleCoreAt G b c)) {ε : ℝ} (hε : 0 ≤ ε)
    (hdeg : ∀ x, ((2 : ℝ) / 3 - ε) * Fintype.card V ≤ G.degree x) :
    ((missingOrderedPairs G S T).card : ℝ) ≤ 3 * ε * (Fintype.card V : ℝ)^2 := by
  refine (triangleCore_missingOrderedPairs_le G h4 hbc hS hT hdeg).trans ?_
  have hs : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S
  have h := mul_le_mul_of_nonneg_right hs (by positivity : 0 ≤ 3 * ε * Fintype.card V)
  nlinarith only [h]

end SingletonTransfer.Structure
