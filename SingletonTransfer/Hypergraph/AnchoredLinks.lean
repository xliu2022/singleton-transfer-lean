module

public import SingletonTransfer.Hypergraph.GeneralCodegree
public import SingletonTransfer.Weighted.UniformInjectionExtension
public import SingletonTransfer.Weighted.TothDenseProduct

/-!
# Actual ordinary links at a prescribed injection of anchors

The link lives on the complement of the anchor image. Its neighborhoods are
identified exactly with the original hypergraph's coface neighborhoods, so
the degree bound is inherited from the original host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open InjectionChannel

universe u

variable {V : Type u} [Fintype V] [DecidableEq V] {m : ℕ}

def anchoredLink (G : KGraph (m + 2) V) (a : Fin m ↪ V) :
    remaining a → remaining a → Prop :=
  fun x y => insert x.val (insert y.val (used a)) ∈ G.edges

theorem anchoredLink_symmetric (G : KGraph (m + 2) V) (a : Fin m ↪ V) :
    Std.Symm (G.anchoredLink a) := by
  constructor
  intro x y h
  simpa only [anchoredLink, Finset.insert_comm] using h

theorem anchoredLink_neighbor_image (G : KGraph (m + 2) V) (a : Fin m ↪ V)
    (x : remaining a) :
    (GraphExpansion.neighbors (G.anchoredLink a) {x}).image Subtype.val =
      G.neighbors (insert x.val (used a)) := by
  classical
  have hx : x.val ∉ used a := (Finset.mem_sdiff.mp x.property).2
  have he : (insert x.val (used a)).card + 1 = m + 2 := by
    rw [Finset.card_insert_of_notMem hx, card_used, Fintype.card_fin]
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
    obtain ⟨w, hw, hzw⟩ := (GraphExpansion.mem_neighbors _ _ z).mp hz
    have hwx : w = x := Finset.mem_singleton.mp hw
    subst w
    exact mem_neighbors.mpr hzw
  · intro hy
    have hyout := neighbor_not_mem he hy
    have hya : y ∈ remaining a := by
      apply Finset.mem_sdiff.mpr
      exact ⟨Finset.mem_univ _, fun h => hyout (Finset.mem_insert_of_mem h)⟩
    refine Finset.mem_image.mpr ⟨⟨y, hya⟩, ?_, rfl⟩
    exact (GraphExpansion.mem_neighbors _ _ _).mpr ⟨x, Finset.mem_singleton_self _,
      mem_neighbors.mp hy⟩

theorem anchoredLink_degree_eq (G : KGraph (m + 2) V) (a : Fin m ↪ V)
    (x : remaining a) :
    (GraphExpansion.neighbors (G.anchoredLink a) {x}).card =
      G.codegree (insert x.val (used a)) := by
  rw [codegree, ← anchoredLink_neighbor_image, Finset.card_image_of_injective _ Subtype.val_injective]

theorem HasMinCodegree.anchoredLink_degree {G : KGraph (m + 2) V} {d : ℝ}
    (hG : G.HasMinCodegree d) (a : Fin m ↪ V) (x : remaining a) :
    d ≤ ((GraphExpansion.neighbors (G.anchoredLink a) {x}).card : ℝ) := by
  rw [anchoredLink_degree_eq]
  apply hG
  have hx : x.val ∉ used a := (Finset.mem_sdiff.mp x.property).2
  rw [Finset.card_insert_of_notMem hx, card_used, Fintype.card_fin]

theorem HasMinCodegree.anchoredLink_relative_degree {G : KGraph (m + 2) V} {r : ℝ}
    (hG : G.HasMinCodegree ((1 - r) * Fintype.card V)) (hr : r ≤ 1)
    (a : Fin m ↪ V) (x : remaining a) :
    (1 - r) * Fintype.card (remaining a) ≤
      ((GraphExpansion.neighbors (G.anchoredLink a) {x}).card : ℝ) := by
  have hc : (Fintype.card (remaining a) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast (show Fintype.card (remaining a) ≤ Fintype.card V by
      rw [Fintype.card_coe]
      exact Finset.card_le_univ _)
  exact (mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hr)).trans
    (hG.anchoredLink_degree a x)

end SingletonTransfer.KGraph
