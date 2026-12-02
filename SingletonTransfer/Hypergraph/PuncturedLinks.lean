module

public import SingletonTransfer.Hypergraph.AnchoredLinks
public import SingletonTransfer.Weighted.PuncturedNeighborhood
public import SingletonTransfer.Weighted.UniformDenseKernel

/-! # Actual links and one-sided neighborhoods at arbitrary finite partial injections -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Finset InjectionChannel PrescribedInjection WeightedKernel Reduced.Sampling

universe u v

attribute [local instance] Classical.propDecidable

variable {P : Type u} {X : Type v} [Fintype X] [DecidableEq X]
  {S : Finset P} {k : ℕ}

def puncturedLink (G : KGraph k X) (a : S ↪ X) : FreeVal a → FreeVal a → Prop :=
  fun x y => insert x.val (insert y.val (used a)) ∈ G.edges

omit [Fintype X] in
theorem puncturedLink_symmetric (G : KGraph k X) (a : S ↪ X) :
    Std.Symm (G.puncturedLink a) := by
  constructor
  intro x y h
  simpa only [puncturedLink, insert_comm] using h

omit [Fintype X] in
theorem freeVal_not_mem_used (a : S ↪ X) (x : FreeVal a) : x.val ∉ used a := by
  intro hx
  obtain ⟨p, _, hp⟩ := mem_image.mp hx
  exact x.property ⟨p, hp⟩

theorem puncturedLink_neighbor_image (G : KGraph k X) (a : S ↪ X)
    (hS : S.card + 2 = k) (x : FreeVal a) :
    (GraphExpansion.neighbors (G.puncturedLink a) {x}).image Subtype.val =
      G.neighbors (insert x.val (used a)) := by
  have he : (insert x.val (used a)).card + 1 = k := by
    rw [card_insert_of_notMem (freeVal_not_mem_used a x), card_used, Fintype.card_coe]
    omega
  ext y
  constructor
  · intro hy
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hy
    obtain ⟨w, hw, hzw⟩ := (GraphExpansion.mem_neighbors _ _ z).mp hz
    have hwx : w = x := mem_singleton.mp hw
    subst w
    exact mem_neighbors.mpr hzw
  · intro hy
    have hyout := neighbor_not_mem he hy
    have hfree : y ∉ Set.range (a : S → X) := by
      rintro ⟨p, rfl⟩
      exact hyout (mem_insert_of_mem (mem_image.mpr ⟨p, mem_univ _, rfl⟩))
    refine mem_image.mpr ⟨⟨y, hfree⟩, ?_, rfl⟩
    exact (GraphExpansion.mem_neighbors _ _ _).mpr
      ⟨x, mem_singleton_self _, mem_neighbors.mp hy⟩

theorem puncturedLink_degree_eq (G : KGraph k X) (a : S ↪ X)
    (hS : S.card + 2 = k) (x : FreeVal a) :
    (GraphExpansion.neighbors (G.puncturedLink a) {x}).card =
      G.codegree (insert x.val (used a)) := by
  rw [codegree, ← puncturedLink_neighbor_image G a hS,
    card_image_of_injective _ Subtype.val_injective]

theorem HasMinCodegree.exists_puncturedLink_kernel {G : KGraph k X} {r : ℝ}
    (hG : G.HasMinCodegree ((1 - r) * Fintype.card X))
    (hr : 0 < r) (hr3 : r ≤ 1 / 3) (a : S ↪ X)
    (hS : S.card + 2 = k) (hn : k ≤ Fintype.card X) :
    ∃ K : FreeVal a → FreeVal a → ℝ,
      (∀ x y, 0 ≤ K x y) ∧ Supported (G.puncturedLink a) K ∧
      DoublyStochastic (uniformWeight (FreeVal a)) K ∧
      MeanZeroBound (uniformWeight (FreeVal a)) K (3 * r) := by
  let instFree : Nonempty (FreeVal a) := Fintype.card_pos_iff.mp (by
    rw [card_freeVal]
    omega)
  have hsize : (Fintype.card (FreeVal a) : ℝ) ≤ Fintype.card X := by
    exact_mod_cast Fintype.card_subtype_le (fun x => x ∉ Set.range (a : S → X))
  apply GraphExpansion.exists_uniform_mixingKernel (G.puncturedLink a)
    (puncturedLink_symmetric G a) hr hr3
  intro x
  rw [puncturedLink_degree_eq G a hS]
  apply (mul_le_mul_of_nonneg_left hsize (show 0 ≤ 1 - r by linarith only [hr3])).trans
  apply hG
  rw [card_insert_of_notMem (freeVal_not_mem_used a x), card_used, Fintype.card_coe]
  omega

theorem HasMinCodegree.punctured_neighbor_mean {G : KGraph k X} {r : ℝ}
    (hG : G.HasMinCodegree ((1 - r) * Fintype.card X))
    (hr : r < 1) (a : S ↪ X) (hS : S.card + 1 = k)
    (hn : 0 < Fintype.card X) (f : X → ℝ) (hf : ∀ x, f x ∈ Set.Icc (0 : ℝ) 1) :
    mean (uniformWeight (FreeVal a)) (fun x => f x.val) ≤
      mean (uniformWeight (G.neighbors (used a))) (fun x => f x.val) + r := by
  have he : (used a).card + 1 = k := by simpa only [card_used, Fintype.card_coe] using hS
  apply mean_freeVal_le_uniform_subset a (G.neighbors (used a)) _ hn hr (hG _ he) f hf
  intro x hx
  rintro ⟨p, rfl⟩
  exact neighbor_not_mem he hx (mem_image.mpr ⟨p, mem_univ _, rfl⟩)

end SingletonTransfer.KGraph
