module

public import SingletonTransfer.Structure.WeightedProfiles
public import SingletonTransfer.Palette.HomDensityWeights

/-! # Two disjoint source graphs and the exact product of finite homomorphism densities -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open Palette
open scoped BigOperators

universe u v w
variable {k : ℕ} {U : Type u} {V : Type v} {D : Type w}
  [Fintype U] [Fintype V] [Fintype D] [DecidableEq U] [DecidableEq V] [DecidableEq D]
attribute [local instance] Classical.propDecidable

def disjointSum (A : KGraph k U) (B : KGraph k V) : KGraph k (U ⊕ V) where
  edges := A.edges.image (Finset.image Sum.inl) ∪ B.edges.image (Finset.image Sum.inr)
  uniform := by
    intro e he
    rcases Finset.mem_union.mp he with hleft | hright
    · obtain ⟨e, hA, rfl⟩ := Finset.mem_image.mp hleft
      rw [Finset.card_image_of_injective e Sum.inl_injective]
      exact A.uniform e hA
    · obtain ⟨e, hB, rfl⟩ := Finset.mem_image.mp hright
      rw [Finset.card_image_of_injective e Sum.inr_injective]
      exact B.uniform e hB

omit [Fintype U] [Fintype V] in
theorem mem_edges_disjointSum (A : KGraph k U) (B : KGraph k V) (e : Finset (U ⊕ V)) :
    e ∈ (A.disjointSum B).edges ↔
      (∃ a ∈ A.edges, a.image Sum.inl = e) ∨ (∃ b ∈ B.edges, b.image Sum.inr = e) := by
  simp only [disjointSum, Finset.mem_union, Finset.mem_image]

omit [Fintype V] [DecidableEq V] in
theorem mem_homFunctions_toPalette_iff_edges (A : KGraph k U) (G : KGraph k D) (f : U → D) :
    f ∈ homFunctions A.toPalette G.toPalette ↔ ∀ e ∈ A.edges, e.image f ∈ G.edges := by
  constructor
  · intro hf
    exact (Hom.ofPalette ⟨f, mem_homFunctions.mp hf⟩).map_edge
  · intro hf
    exact mem_homFunctions.mpr (KGraph.Hom.toPalette (⟨f, hf⟩ : KGraph.Hom A G)).map_tuple

theorem homFunctions_disjointSum_iff (A : KGraph k U) (B : KGraph k V) (G : KGraph k D)
    (f : U → D) (g : V → D) :
    Sum.elim f g ∈ homFunctions (A.disjointSum B).toPalette G.toPalette ↔
      f ∈ homFunctions A.toPalette G.toPalette ∧ g ∈ homFunctions B.toPalette G.toPalette := by
  constructor
  · intro h
    have hmap := (mem_homFunctions_toPalette_iff_edges _ _ _).mp h
    constructor
    · apply (mem_homFunctions_toPalette_iff_edges _ _ _).mpr
      intro e he
      have hh := hmap (e.image Sum.inl)
        ((mem_edges_disjointSum A B _).mpr (Or.inl ⟨e, he, rfl⟩))
      simpa only [Finset.image_image, Function.comp_def, Sum.elim_inl] using hh
    · apply (mem_homFunctions_toPalette_iff_edges _ _ _).mpr
      intro e he
      have hh := hmap (e.image Sum.inr)
        ((mem_edges_disjointSum A B _).mpr (Or.inr ⟨e, he, rfl⟩))
      simpa only [Finset.image_image, Function.comp_def, Sum.elim_inr] using hh
  · rintro ⟨hf, hg⟩
    have hfm := (mem_homFunctions_toPalette_iff_edges _ _ _).mp hf
    have hgm := (mem_homFunctions_toPalette_iff_edges _ _ _).mp hg
    apply (mem_homFunctions_toPalette_iff_edges _ _ _).mpr
    intro e he
    rcases (mem_edges_disjointSum A B e).mp he with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · simpa only [Finset.image_image, Function.comp_def, Sum.elim_inl] using hfm a ha
    · simpa only [Finset.image_image, Function.comp_def, Sum.elim_inr] using hgm b hb

theorem card_homFunctions_disjointSum (A : KGraph k U) (B : KGraph k V) (G : KGraph k D) :
    (homFunctions (A.disjointSum B).toPalette G.toPalette).card =
      (homFunctions A.toPalette G.toPalette).card * (homFunctions B.toPalette G.toPalette).card := by
  rw [← Finset.card_product]
  symm
  apply Finset.card_bij (fun p _ => Sum.elim p.1 p.2)
  · intro p hp
    exact (homFunctions_disjointSum_iff A B G p.1 p.2).mpr (Finset.mem_product.mp hp)
  · intro p _ t _ h
    apply Prod.ext
    · funext x
      exact congrFun h (Sum.inl x)
    · funext y
      exact congrFun h (Sum.inr y)
  · intro f hf
    have he : Sum.elim (f ∘ Sum.inl) (f ∘ Sum.inr) = f := by
      funext x
      cases x <;> rfl
    refine ⟨(f ∘ Sum.inl, f ∘ Sum.inr), ?_, he⟩
    apply Finset.mem_product.mpr
    apply (homFunctions_disjointSum_iff A B G _ _).mp
    rwa [he]

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel

variable {k n : ℕ}

/-- The canonical finite test consisting of two vertex-disjoint prescribed source graphs. -/
def disjointTest (A B : FiniteGraph k) : FiniteGraph k :=
  ⟨A.1+B.1, (A.2.disjointSum B.2).relabel finSumFinEquiv⟩

theorem finiteHomDensity_disjointTest (A B : FiniteGraph k) (G : KGraph k (Fin n))
    (hn : 0 < n) :
    finiteHomDensity (disjointTest A B) G = finiteHomDensity A G * finiteHomDensity B G := by
  change homDensity ((A.2.disjointSum B.2).relabel finSumFinEquiv).toPalette G.toPalette
    (uniformFinWeight n) = _
  rw [Structure.homDensity_relabel _ _ _ (isProbabilityWeight_uniformFinWeight hn)]
  simp only [finiteHomDensity, homDensity_uniformFin, card_homFunctions_disjointSum,
    Fintype.card_sum, Fintype.card_fin, Nat.cast_mul, pow_add, mul_div_mul_comm]

end SingletonTransfer.Structure
