module

public import SingletonTransfer.Structure.EditRestriction
public import SingletonTransfer.Structure.NearExtremal

/-!
# Adjusting a finite data graph to a nearby order

Keep the first `min(n,m)` old vertices and then add isolated vertices up
to order `m`.  The operation preserves homomorphism-freeness at positive
orders, and its exact deleted-edge count has the usual vertex-incidence
bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u v
variable {k : ℕ} {V : Type u} {W : Type v} [DecidableEq V] [DecidableEq W]

/-- Embed all existing vertices into a larger ground set; unused vertices are isolated. -/
def imageGraph (G : KGraph k V) (f : V ↪ W) : KGraph k W where
  edges := G.edges.image (fun e => e.image f)
  uniform := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ f.injective]
    exact G.uniform s hs

omit [DecidableEq V] in
@[simp] theorem card_edges_imageGraph (G : KGraph k V) (f : V ↪ W) :
    (imageGraph G f).edges.card = G.edges.card :=
  Finset.card_image_of_injective _ (Finset.image_injective f.injective)

/-- Redirecting the added isolated vertices to any old vertex is a homomorphism. -/
def imageGraphProjection [Nonempty V] (G : KGraph k V) (f : V ↪ W) : Hom (imageGraph G f) G where
  toFun := Function.invFun f
  map_edge := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    have h : Function.invFun f ∘ f = id := funext (Function.leftInverse_invFun f.injective)
    simpa only [Finset.image_image, h, Finset.image_id] using hs

def prefixVertices (n m : ℕ) : Finset (Fin n) := Finset.univ.filter (fun x => x.val < m)

@[simp] theorem mem_prefixVertices {n m : ℕ} (x : Fin n) :
    x ∈ prefixVertices n m ↔ x.val < m := by simp [prefixVertices]

def prefixInclusion (n m : ℕ) : prefixVertices n m ↪ Fin m where
  toFun x := ⟨x.val.val, (mem_prefixVertices x.val).mp x.property⟩
  inj' := fun _ _ h => Subtype.ext (Fin.ext (congrArg (Fin.val : Fin m → ℕ) h))

theorem card_prefixVertices (n m : ℕ) : (prefixVertices n m).card = min n m := by
  have h : (Finset.univ : Finset (Fin (min n m))).card = (prefixVertices n m).card := by
    apply Finset.card_bij (fun x _ => (⟨x.val, lt_of_lt_of_le x.isLt (min_le_left _ _)⟩ : Fin n))
    · intro x _
      exact (mem_prefixVertices _).mpr (lt_of_lt_of_le x.isLt (min_le_right _ _))
    · intro x _ y _ hxy
      exact Fin.ext (congrArg (Fin.val : Fin n → ℕ) hxy)
    · intro x hx
      refine ⟨⟨x.val, lt_min x.isLt ((mem_prefixVertices _).mp hx)⟩, Finset.mem_univ _, ?_⟩
      rfl
  simpa only [Finset.card_univ, Fintype.card_fin] using h.symm

theorem card_compl_prefixVertices (n m : ℕ) :
    ((prefixVertices n m)ᶜ : Finset (Fin n)).card = n - m := by
  rw [Finset.card_compl, Fintype.card_fin, card_prefixVertices]
  omega

def resizeGraph {n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) : KGraph k (Fin m) :=
  imageGraph (G.induce (prefixVertices n m)) (prefixInclusion n m)

theorem resizeGraph_edges_card {n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) :
    (resizeGraph G m).edges.card = (G.edges.filter (fun e => e ⊆ prefixVertices n m)).card := by
  rw [resizeGraph, card_edges_imageGraph, card_edges_induce]

theorem homFree_resizeGraph {n m : ℕ} (G : KGraph k (Fin n)) (hn : 0 < n) (hm : 0 < m)
    {U : Type v} [DecidableEq U] (F : KGraph k U) (hG : G.HomFree F) :
    (resizeGraph G m).HomFree F := by
  let : Nonempty (prefixVertices n m) := ⟨⟨⟨0, hn⟩, (mem_prefixVertices _).mpr hm⟩⟩
  exact hG.precomp ((G.induceEmbedding (prefixVertices n m)).toHom.comp
    (imageGraphProjection (G.induce (prefixVertices n m)) (prefixInclusion n m)))

def resizeDeletedEdges {n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) : Finset (Finset (Fin n)) :=
  G.edges.filter (fun e => ¬e ⊆ prefixVertices n m)

theorem resize_edges_card_add_deleted {n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) :
    (resizeGraph G m).edges.card + (resizeDeletedEdges G m).card = G.edges.card := by
  rw [resizeGraph_edges_card]
  exact Finset.card_filter_add_card_filter_not (s := G.edges) (fun e => e ⊆ prefixVertices n m)

theorem resize_deleted_le {n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) (hk : 0 < k) :
    (resizeDeletedEdges G m).card ≤ (n - m) * (n - 1).choose (k - 1) := by
  have hsub : resizeDeletedEdges G m ⊆ incidentSets k (prefixVertices n m)ᶜ := by
    intro e he
    obtain ⟨he, hnot⟩ := Finset.mem_filter.mp he
    apply (mem_incidentSets _ _).mpr
    refine ⟨G.uniform _ he, ?_⟩
    simp only [Finset.subset_iff] at hnot
    push Not at hnot
    obtain ⟨x, hx, hxnot⟩ := hnot
    exact ⟨x, hx, Finset.mem_compl.mpr hxnot⟩
  exact (Finset.card_le_card hsub).trans
    (by simpa only [card_compl_prefixVertices, Fintype.card_fin] using
      card_incidentSets_le ((prefixVertices n m)ᶜ : Finset (Fin n)) hk)

theorem uniformValue_resize_weighted {n m : ℕ} (G : KGraph k (Fin n))
    (hn : 0 < n) (hm : 0 < m) :
    G.uniformValue - ((m : ℝ) / n) ^ k * (resizeGraph G m).uniformValue =
      editScale k (Fin n) * (resizeDeletedEdges G m).card := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
  have hc : (G.edges.card : ℝ) = (resizeGraph G m).edges.card + (resizeDeletedEdges G m).card := by
    exact_mod_cast (resize_edges_card_add_deleted G m).symm
  rw [uniformValue_eq, uniformValue_eq, editScale]
  simp only [Fintype.card_fin]
  rw [hc, div_pow]
  field_simp
  ring

/-- The old-order normalization makes the deleted-vertex error explicit. -/
theorem uniformValue_resize_gap_bounds {n m : ℕ} (G : KGraph k (Fin n))
    (hn : 0 < n) (hm : 0 < m) (hk : 0 < k) :
    0 ≤ G.uniformValue - ((m : ℝ) / n) ^ k * (resizeGraph G m).uniformValue ∧
      G.uniformValue - ((m : ℝ) / n) ^ k * (resizeGraph G m).uniformValue ≤
        (k : ℝ) / n * (n - m : ℕ) := by
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  rw [uniformValue_resize_weighted G hn hm]
  constructor
  · exact mul_nonneg editScale_nonneg (Nat.cast_nonneg _)
  have hd : ((resizeDeletedEdges G m).card : ℝ) ≤
      ((n - m : ℕ) : ℝ) * (n - 1).choose (k - 1) := by
    exact_mod_cast resize_deleted_le G m hk
  calc
    _ ≤ editScale k (Fin n) * (((n - m : ℕ) : ℝ) * (n - 1).choose (k - 1)) :=
      mul_le_mul_of_nonneg_left hd editScale_nonneg
    _ = (editScale k (Fin n) * (n - 1).choose (k - 1)) * (n - m : ℕ) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (by simpa only [Fintype.card_fin] using editScale_mul_choose_le (U := Fin n) hk)
      (Nat.cast_nonneg _)

omit [DecidableEq V] in
theorem edges_eq_empty_of_card_lt [Fintype V] (G : KGraph k V)
    (h : Fintype.card V < k) : G.edges = ∅ := by
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro e he
  have hc := Finset.card_le_univ e
  rw [G.uniform e he] at hc
  omega

theorem homFree_resizeGraph_all_orders {n m : ℕ} (G : KGraph k (Fin n)) (hk : 0 < k)
    {U : Type v} [DecidableEq U] (F : KGraph k U) (hF : F.edges.Nonempty)
    (hG : G.HomFree F) : (resizeGraph G m).HomFree F := by
  by_cases hn : 0 < n
  · by_cases hm : 0 < m
    · exact homFree_resizeGraph G hn hm F hG
    · have hempty : resizeGraph G m = empty k (Fin m) := by
        apply KGraph.ext
        exact edges_eq_empty_of_card_lt _ (by simp only [Fintype.card_fin]; omega)
      rw [hempty]
      exact empty_homFree hF
  · have hempty : resizeGraph G m = empty k (Fin m) := by
      apply KGraph.ext
      apply Finset.card_eq_zero.mp
      rw [resizeGraph_edges_card,
        edges_eq_empty_of_card_lt G (by simp only [Fintype.card_fin]; omega)]
      simp
    rw [hempty]
    exact empty_homFree hF

end SingletonTransfer.KGraph
