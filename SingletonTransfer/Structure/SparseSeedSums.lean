module

public import SingletonTransfer.Constructions.CloneLinearConstraints
public import SingletonTransfer.Structure.SamplingDisjointGraph
public import SingletonTransfer.Structure.FiniteVertexDeletion
public import SingletonTransfer.Structure.EditRelabel

/-!
# Exact degree counts for disjoint finite seed components

Disjoint copies and disjoint sums preserve the degrees of their components.
The sum of squared ordered pair codegrees is an actual isomorphism invariant,
and is additive over components.  These statements count the original edges.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {A : Type u} {V : Type v} {W : Type w}
  [Fintype A] [Fintype V] [Fintype W]
  [DecidableEq A] [DecidableEq V] [DecidableEq W]

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem pairEdges_cloneConstraints_same (G : KGraph k V) (a : A) (x y : V) :
    (cloneConstraints (V := A) G).pairEdges (a, x) (a, y) =
      (G.pairEdges x y).image (fun e => e.image (cloneClass a)) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hx, hy, hxy⟩ := (mem_pairEdges _ _ _ _).mp he
    obtain ⟨b, s, hs, rfl⟩ := (mem_cloneConstraints G _).mp he
    obtain ⟨z, hz, hza⟩ := Finset.mem_image.mp hx
    have hba : b = a := congrArg Prod.fst hza
    subst b
    have hx' : x ∈ s := (show z = x from congrArg Prod.snd hza) ▸ hz
    have hy' : y ∈ s := by
      obtain ⟨w, hw, hwy⟩ := Finset.mem_image.mp hy
      exact (show w = y from congrArg Prod.snd hwy) ▸ hw
    exact Finset.mem_image.mpr ⟨s,
      (mem_pairEdges G x y s).mpr ⟨hs, hx', hy', fun h => hxy (by rw [h])⟩, rfl⟩
  · intro he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs, hx, hy, hxy⟩ := (mem_pairEdges G x y s).mp hs
    exact (mem_pairEdges _ _ _ _).mpr
      ⟨(mem_cloneConstraints G _).mpr ⟨a, s, hs, rfl⟩,
        Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_image.mpr ⟨y, hy, rfl⟩,
        fun h => hxy (congrArg Prod.snd h)⟩

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem pairEdges_cloneConstraints_ne (G : KGraph k V) {a b : A} (hab : a ≠ b)
    (x y : V) : (cloneConstraints (V := A) G).pairEdges (a, x) (b, y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, hx, hy, _⟩ := (mem_pairEdges _ _ _ _).mp he
  obtain ⟨c, s, _, rfl⟩ := (mem_cloneConstraints G _).mp he
  obtain ⟨z, _, hz⟩ := Finset.mem_image.mp hx
  obtain ⟨t, _, ht⟩ := Finset.mem_image.mp hy
  exact hab ((congrArg Prod.fst hz).symm.trans (congrArg Prod.fst ht))

omit [Fintype V] [Fintype W] [DecidableEq W] in
theorem pairCodegree_cloneConstraints (G : KGraph k V) (a b : A) (x y : V) :
    (cloneConstraints (V := A) G).pairCodegree (a, x) (b, y) =
      if a = b then G.pairCodegree x y else 0 := by
  by_cases hab : a = b
  · subst b
    simp only [pairCodegree, pairEdges_cloneConstraints_same,
      Finset.card_image_of_injective _ (Finset.image_injective (cloneClass a).injective),
      ite_true]
  · simp only [pairCodegree, pairEdges_cloneConstraints_ne G hab,
      Finset.card_empty, ite_eq_right hab]

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
theorem pairEdges_disjointSum_left (G : KGraph k V) (H : KGraph k W) (x y : V) :
    (G.disjointSum H).pairEdges (Sum.inl x) (Sum.inl y) =
      (G.pairEdges x y).image (Finset.image Sum.inl) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hx, hy, hxy⟩ := (mem_pairEdges _ _ _ _).mp he
    rcases (mem_edges_disjointSum G H _).mp he with ⟨s, hs, rfl⟩ | ⟨s, _, rfl⟩
    · refine Finset.mem_image.mpr ⟨s, (mem_pairEdges G x y s).mpr ?_, rfl⟩
      exact ⟨hs, by simpa using hx, by simpa using hy,
        fun h => hxy (congrArg Sum.inl h)⟩
    · simp at hx
  · intro he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs, hx, hy, hxy⟩ := (mem_pairEdges G x y s).mp hs
    exact (mem_pairEdges _ _ _ _).mpr
      ⟨(mem_edges_disjointSum G H _).mpr (Or.inl ⟨s, hs, rfl⟩),
        Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_image.mpr ⟨y, hy, rfl⟩,
        fun h => hxy (Sum.inl_injective h)⟩

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
theorem pairEdges_disjointSum_right (G : KGraph k V) (H : KGraph k W) (x y : W) :
    (G.disjointSum H).pairEdges (Sum.inr x) (Sum.inr y) =
      (H.pairEdges x y).image (Finset.image Sum.inr) := by
  ext e
  constructor
  · intro he
    obtain ⟨he, hx, hy, hxy⟩ := (mem_pairEdges _ _ _ _).mp he
    rcases (mem_edges_disjointSum G H _).mp he with ⟨s, _, rfl⟩ | ⟨s, hs, rfl⟩
    · simp at hx
    · refine Finset.mem_image.mpr ⟨s, (mem_pairEdges H x y s).mpr ?_, rfl⟩
      exact ⟨hs, by simpa using hx, by simpa using hy,
        fun h => hxy (congrArg Sum.inr h)⟩
  · intro he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    obtain ⟨hs, hx, hy, hxy⟩ := (mem_pairEdges H x y s).mp hs
    exact (mem_pairEdges _ _ _ _).mpr
      ⟨(mem_edges_disjointSum G H _).mpr (Or.inr ⟨s, hs, rfl⟩),
        Finset.mem_image.mpr ⟨x, hx, rfl⟩,
        Finset.mem_image.mpr ⟨y, hy, rfl⟩,
        fun h => hxy (Sum.inr_injective h)⟩

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
theorem pairEdges_disjointSum_cross (G : KGraph k V) (H : KGraph k W) (x : V) (y : W) :
    (G.disjointSum H).pairEdges (Sum.inl x) (Sum.inr y) = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  obtain ⟨he, hx, hy, _⟩ := (mem_pairEdges _ _ _ _).mp he
  rcases (mem_edges_disjointSum G H _).mp he with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩
  · simp at hy
  · simp at hx

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
@[simp] theorem pairCodegree_disjointSum_left (G : KGraph k V) (H : KGraph k W) (x y : V) :
    (G.disjointSum H).pairCodegree (Sum.inl x) (Sum.inl y) = G.pairCodegree x y := by
  simp only [pairCodegree, pairEdges_disjointSum_left,
    Finset.card_image_of_injective _ (Finset.image_injective Sum.inl_injective)]

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
@[simp] theorem pairCodegree_disjointSum_right (G : KGraph k V) (H : KGraph k W) (x y : W) :
    (G.disjointSum H).pairCodegree (Sum.inr x) (Sum.inr y) = H.pairCodegree x y := by
  simp only [pairCodegree, pairEdges_disjointSum_right,
    Finset.card_image_of_injective _ (Finset.image_injective Sum.inr_injective)]

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
@[simp] theorem pairCodegree_disjointSum_cross (G : KGraph k V) (H : KGraph k W) (x : V) (y : W) :
    (G.disjointSum H).pairCodegree (Sum.inl x) (Sum.inr y) = 0 := by
  simp only [pairCodegree, pairEdges_disjointSum_cross, Finset.card_empty]

omit [Fintype A] [Fintype V] [Fintype W] [DecidableEq A] in
@[simp] theorem pairCodegree_disjointSum_cross' (G : KGraph k V) (H : KGraph k W) (x : V) (y : W) :
    (G.disjointSum H).pairCodegree (Sum.inr y) (Sum.inl x) = 0 := by
  rw [pairCodegree_comm, pairCodegree_disjointSum_cross]

omit [Fintype W] [DecidableEq W] in
theorem vertexDegree_cloneConstraints (G : KGraph 3 V) (a : A) (x : V) :
    (cloneConstraints (V := A) G).vertexDegree (a, x) = G.vertexDegree x := by
  have h := (cloneConstraints (V := A) G).sum_pairCodegree_vertex (a, x)
  have h' : (∑ y : V, G.pairCodegree x y) =
      2 * (cloneConstraints (V := A) G).vertexDegree (a, x) := by
    simpa [Fintype.sum_prod_type, pairCodegree_cloneConstraints, Finset.sum_ite_irrel] using h
  have hG := G.sum_pairCodegree_vertex x
  simp only [Nat.reduceSub] at hG
  omega

omit [Fintype A] [DecidableEq A] in
@[simp] theorem vertexDegree_disjointSum_left (G : KGraph 3 V) (H : KGraph 3 W) (x : V) :
    (G.disjointSum H).vertexDegree (Sum.inl x) = G.vertexDegree x := by
  have h := (G.disjointSum H).sum_pairCodegree_vertex (Sum.inl x)
  simp only [Fintype.sum_sum_type, pairCodegree_disjointSum_left,
    pairCodegree_disjointSum_cross, Finset.sum_const_zero, add_zero, Nat.reduceSub] at h
  have hG := G.sum_pairCodegree_vertex x
  simp only [Nat.reduceSub] at hG
  omega

omit [Fintype A] [DecidableEq A] in
@[simp] theorem vertexDegree_disjointSum_right (G : KGraph 3 V) (H : KGraph 3 W) (x : W) :
    (G.disjointSum H).vertexDegree (Sum.inr x) = H.vertexDegree x := by
  have h := (G.disjointSum H).sum_pairCodegree_vertex (Sum.inr x)
  simp only [Fintype.sum_sum_type, pairCodegree_disjointSum_right,
    pairCodegree_disjointSum_cross', Finset.sum_const_zero, zero_add, Nat.reduceSub] at h
  have hH := H.sum_pairCodegree_vertex x
  simp only [Nat.reduceSub] at hH
  omega

omit [Fintype A] [DecidableEq A] in
theorem vertexDegree_relabel_three (G : KGraph 3 V) (e : V ≃ W) (x : V) :
    (G.relabel e).vertexDegree (e x) = G.vertexDegree x := by
  have h := (G.relabel e).sum_pairCodegree_vertex (e x)
  have hs : (∑ y : W, (G.relabel e).pairCodegree (e x) y) =
      ∑ y : V, G.pairCodegree x y := by
    simpa only [pairCodegree_relabel] using
      (e.sum_comp (fun y : W => (G.relabel e).pairCodegree (e x) y)).symm
  rw [hs, G.sum_pairCodegree_vertex x] at h
  simp only [Nat.reduceSub] at h
  omega

omit [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W] in
def pairSquareSum (G : KGraph k V) : ℕ := ∑ x : V, ∑ y : V, G.pairCodegree x y ^ 2

omit [Fintype A] [DecidableEq A] in
theorem pairSquareSum_relabel (G : KGraph k V) (e : V ≃ W) :
    (G.relabel e).pairSquareSum = G.pairSquareSum := by
  unfold pairSquareSum
  rw [← e.sum_comp]
  apply Finset.sum_congr rfl
  intro x _
  rw [← e.sum_comp]
  simp only [pairCodegree_relabel]

omit [Fintype A] [DecidableEq A] in
theorem pairSquareSum_disjointSum (G : KGraph k V) (H : KGraph k W) :
    (G.disjointSum H).pairSquareSum = G.pairSquareSum + H.pairSquareSum := by
  simp [pairSquareSum, Fintype.sum_sum_type]

omit [Fintype W] [DecidableEq W] in
theorem pairSquareSum_cloneConstraints (G : KGraph k V) :
    (cloneConstraints (V := A) G).pairSquareSum = Fintype.card A * G.pairSquareSum := by
  simp [pairSquareSum, Fintype.sum_prod_type, pairCodegree_cloneConstraints,
    Finset.sum_ite_irrel]

omit [Fintype A] [Fintype W] [DecidableEq A] [DecidableEq W] in
theorem edges_card_of_vertexDegree_three (G : KGraph 3 V)
    (hG : ∀ x, G.vertexDegree x = 3) : G.edges.card = Fintype.card V := by
  have h := G.sum_pairCodegree
  rw [Fintype.sum_prod_type] at h
  simp only [G.sum_pairCodegree_vertex, hG, Nat.reduceSub, Nat.reduceMul,
    Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.descFactorial] at h
  omega

end SingletonTransfer.KGraph
