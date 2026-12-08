module

public import SingletonTransfer.Structure.TripartiteRealization
public import SingletonTransfer.Structure.FiniteVertexDeletion

/-!
# Extending a genuine tripartition of an induced graph

Deleted vertices are assigned to class zero. Every additional bad edge
meets the deleted set, so the cost is bounded on the original vertex set.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

/-- The actual one-sided edge difference restricts exactly as its two graphs do. -/
theorem card_sdiff_le_induced_sdiff_add (G T : KGraph 3 V) (S : Finset V) :
    (G.edges \ T.edges).card ≤
      ((G.induce S).edges \ (T.induce S).edges).card + Sᶜ.card * (Fintype.card V)^2 := by
  let D : KGraph 3 V :=
    { edges := G.edges \ T.edges
      uniform := fun e he => G.uniform e (Finset.mem_sdiff.mp he).1 }
  have he : (D.induce S).edges = (G.induce S).edges \ (T.induce S).edges := by
    ext e
    simp only [mem_edges_induce, D, Finset.mem_sdiff]
  have hh := D.card_edges_sub_induce_triple_le S
  have hc : (D.induce S).edges.card ≤ D.edges.card := by
    rw [card_edges_induce]
    exact Finset.card_le_card (Finset.filter_subset _ _)
  rw [he] at hh hc
  change (G.edges \ T.edges).card - _ ≤ _ at hh
  change _ ≤ (G.edges \ T.edges).card at hc
  omega

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph
attribute [local instance] Classical.propDecidable
universe u
variable {V : Type u} [Fintype V] [DecidableEq V]

def extendTripartiteLabel (S : Finset V) (label : S → Fin 3) (x : V) : Fin 3 :=
  if hx : x ∈ S then label ⟨x, hx⟩ else 0

omit [Fintype V] in
@[simp] theorem extendTripartiteLabel_apply (S : Finset V) (label : S → Fin 3) (x : S) :
    extendTripartiteLabel S label x.val = label x := by
  simp only [extendTripartiteLabel, dite_eq_left x.property]

theorem induce_tripartiteGraph_extend (S : Finset V) (label : S → Fin 3) :
    (tripartiteGraph (extendTripartiteLabel S label)).induce S = tripartiteGraph label := by
  have he : (extendTripartiteLabel S label) ∘ Subtype.val = label :=
    funext fun x => extendTripartiteLabel_apply S label x
  apply KGraph.ext
  ext e
  simp only [mem_edges_induce, tripartiteGraph, KGraph.mem_clone,
    Finset.card_image_of_injective e Subtype.val_injective, Finset.image_image]
  rw [he]

theorem card_nontransversal_extend_le (G : KGraph 3 V) (S : Finset V) (label : S → Fin 3) :
    (G.edges \ (tripartiteGraph (extendTripartiteLabel S label)).edges).card ≤
      ((G.induce S).edges \ (tripartiteGraph label).edges).card +
        Sᶜ.card * (Fintype.card V)^2 := by
  have h := G.card_sdiff_le_induced_sdiff_add
    (tripartiteGraph (extendTripartiteLabel S label)) S
  rwa [induce_tripartiteGraph_extend] at h

/-- Both the induced error and the vertex deletion cost retain their
normalization when the partition is extended to the original graph. -/
theorem card_nontransversal_extend_le_scaled (G : KGraph 3 V) (S : Finset V)
    (label : S → Fin 3) {α β : ℝ} (hβ : 0 ≤ β)
    (hdeleted : (Sᶜ.card : ℝ) ≤ α * (Fintype.card V : ℝ))
    (hbad : (((G.induce S).edges \ (tripartiteGraph label).edges).card : ℝ) ≤
      β * (S.card : ℝ)^3) :
    ((G.edges \ (tripartiteGraph (extendTripartiteLabel S label)).edges).card : ℝ) ≤
      (α + β) * (Fintype.card V : ℝ)^3 := by
  have hc : ((G.edges \ (tripartiteGraph (extendTripartiteLabel S label)).edges).card : ℝ) ≤
      (((G.induce S).edges \ (tripartiteGraph label).edges).card : ℝ) +
        (Sᶜ.card : ℝ) * (Fintype.card V : ℝ)^2 := by
    exact_mod_cast card_nontransversal_extend_le G S label
  have hs : (S.card : ℝ) ≤ Fintype.card V := by exact_mod_cast Finset.card_le_univ S
  have hp := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg S.card) hs 3) hβ
  have hd := mul_le_mul_of_nonneg_right hdeleted (sq_nonneg (Fintype.card V : ℝ))
  nlinarith

end SingletonTransfer.Structure
