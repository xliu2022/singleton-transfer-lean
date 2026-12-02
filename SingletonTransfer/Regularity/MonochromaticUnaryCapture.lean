module

public import SingletonTransfer.Regularity.UniformUnaryRefinement

/-!
# Initial unary capture after actual monochromatic absorption

Blocks monochromatic for a refinement of the initial unary hierarchy are
also monochromatic for that initial hierarchy. Consequently every later
unary labeling on these actual blocks refines the initial parent pullback.
The statement uses the actual label refinement and block data, with no
regularity or balance premise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ParentBlocks

open ComplexPartition PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a b d : ℕ → ℕ} {h : ℕ}

/-- Any unary hierarchy on blocks of an actual refining unary partition
captures the original unary labels exactly. -/
theorem refines_initial_unary_of_refines
    (P₀ : Labeling V 1 a) (C : Labeling V 1 b) (hC : C.Refines P₀)
    (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h)
    (Q : Labeling (VertexClass P) 1 d) (p₀ : Profile (Index P) 1 a) :
    Q.Refines (P₀.parentPullback (parent P) (coordinateEmbedding P) p₀) := by
  let pC : Profile (Index P) 1 b :=
    unaryProfile (fun j : Index P => (P j.1).colour j.2)
  have hconstant : Q.Refines
      (C.parentPullback (parent P) (coordinateEmbedding P) pC) := by
    intro Y x y _
    rw [unary_pullback_label C P pC Y x, unary_pullback_label C P pC Y y]
  exact hconstant.trans (hC.parentPullback (parent P) (coordinateEmbedding P) p₀ pC)

end SingletonTransfer.Regularity.ParentBlocks
