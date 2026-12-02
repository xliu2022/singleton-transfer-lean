module

public import SingletonTransfer.Regularity.PairParentSourceRegularity

/-!
# The graph source on concrete monochromatic child blocks

The generic actual pair source bridge applies to the equal blocks already
constructed from arbitrary unary labels. Monochromaticity and exact child
cardinalities are discharged by the block construction itself.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

namespace ParentBlocks

open ComplexPartition PartiteComplex LocalVertices FacePartition

variable {I : Type u} [Fintype I] [LinearOrder I]
  {V : I → Type v} [∀ i, Fintype (V i)] {a : ℕ → ℕ} {h c q : ℕ}

local instance pairParentBlocksSourceDecEqI : DecidableEq I := Classical.decEq _
local instance pairParentBlocksSourceDecEqSigma {A : Type u} {B : A → Type w} :
    DecidableEq (Sigma B) := Classical.decEq _

/-- The concrete blocks from unary refinement satisfy the source bridge
using their proved monochromaticity and exact common block order. -/
theorem regularOn_parentColourPullback_pair_blocks
    (P : Labeling V 1 a)
    (B : ∀ i, InitialVertexPartition ∅ (P.unaryColour i) h)
    [LinearOrder (Index B)] (p₀ : Profile I 1 a)
    (g : ∀ e : Face 2 I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    {n K : ℕ} (hsize : ∀ i, Fintype.card (V i) = n)
    (hK : 0 < K) (hn : n ≤ 2 * K * h) (hq : 0 < q) {δ ε : ℝ}
    (hreg : ∀ (e : Face 2 I) (p : Profile I 1 a) (j : Fin c),
      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
        (relation P p e.val) (FaceTest q e)
        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
          (relation P p e.val)) δ)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hsmall : δ ≤ pairParentSourceTolerance K ε) :
    ∀ (e : Face 2 (Index B)) (j : Fin c),
      RegularOn
        (labelCell (parentColourPullback (parent B) (coordinateEmbedding B) g c₀ e) j)
        Finset.univ (FaceTest q e)
        (relativeDensity
          (labelCell (parentColourPullback (parent B) (coordinateEmbedding B) g c₀ e) j)
          Finset.univ) ε := by
  have ht := regularOn_parentColourPullback_pair
    (I := I) (J := Index B) (V := V) (W := VertexClass B)
    (a := a) (c := c) (q := q) (n := n) (h := h) (K := K) (δ := δ) (ε := ε)
    P (parent B) (coordinateEmbedding B)
    (fun j : Index B => (B j.1).colour j.2)
    (fun j x => coordinate_colour B j x) p₀ g c₀ hsize
    (fun j => card_vertexClass B j) hK hn hq hreg hδ hε hsmall
  intro e j
  have hf := ht e j
  convert hf using 1
  unfold relativeDensity
  congr 1
  apply congrArg (fun E : Finset (LocalVertices (VertexClass B) e.val) => (E.card : ℝ))
  ext x
  simp only [Finset.mem_inter]

end ParentBlocks
end SingletonTransfer.Regularity
