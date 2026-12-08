module

public import SingletonTransfer.Structure.EditResize
public import SingletonTransfer.Structure.EditEquiv

/-!
# The common data graph before and after resizing

The first `min(n,m)` vertices induce exactly the same graph, including
isolated vertices.  This exact equivalence lets the unequal-order join
comparison absorb resizing solely into its vanishing vertex-count error.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

attribute [local instance] Classical.propDecidable

universe u v

theorem mem_imageGraph_image {k : ℕ} {V : Type u} {W : Type v}
    [DecidableEq V] [DecidableEq W] (G : KGraph k V) (f : V ↪ W) (s : Finset V) :
    s.image f ∈ (imageGraph G f).edges ↔ s ∈ G.edges := by
  constructor
  · intro hs
    obtain ⟨t, ht, he⟩ := Finset.mem_image.mp hs
    exact (Finset.image_injective f.injective he) ▸ ht
  · intro hs
    exact Finset.mem_image.mpr ⟨s, hs, rfl⟩

def prefixSwap (n m : ℕ) : prefixVertices n m ≃ prefixVertices m n where
  toFun x := ⟨⟨x.val.val, (mem_prefixVertices x.val).mp x.property⟩,
    (mem_prefixVertices _).mpr x.val.isLt⟩
  invFun x := ⟨⟨x.val.val, (mem_prefixVertices x.val).mp x.property⟩,
    (mem_prefixVertices _).mpr x.val.isLt⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem prefixSwap_symm (n m : ℕ) : (prefixSwap n m).symm = prefixSwap m n := rfl

theorem resizeGraph_induce_prefix {k n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) :
    ((resizeGraph G m).induce (prefixVertices m n)).relabel (prefixSwap m n) =
      G.induce (prefixVertices n m) := by
  change ((resizeGraph G m).induce (prefixVertices m n)).relabel (prefixSwap n m).symm = _
  rw [induce_relabel_equiv]
  apply KGraph.ext
  ext s
  rw [mem_clone, mem_edges_induce]
  change (s.card = k ∧ s.image (prefixInclusion n m) ∈
    (imageGraph (G.induce (prefixVertices n m)) (prefixInclusion n m)).edges) ↔ _
  rw [mem_imageGraph_image, mem_edges_induce]
  constructor
  · exact And.right
  · intro hs
    refine ⟨?_, hs⟩
    simpa only [Finset.card_image_of_injective _ Subtype.val_injective] using G.uniform _ hs

theorem editDistance_resizeGraph_prefix_zero {k n : ℕ} (G : KGraph k (Fin n)) (m : ℕ) :
    editDistance (G.induce (prefixVertices n m))
      (((resizeGraph G m).induce (prefixVertices m n)).relabel (prefixSwap m n)) = 0 := by
  rw [resizeGraph_induce_prefix, editDistance_self]

end SingletonTransfer.KGraph
