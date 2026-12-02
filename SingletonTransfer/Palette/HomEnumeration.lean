module

public import SingletonTransfer.Palette.FiniteSearch

/-!
# Enumerating actual palette homomorphisms

Finite functions are filtered by the tuple-preservation condition. The
resulting finite type contains the actual homomorphism records, so finite
pattern catalogues can retain their specified maps.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}
  [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W]

def homFunctionEquiv (P : Palette k V) (Q : Palette k W) :
    {f : V → W // ∀ t ∈ P.tuples, f ∘ t ∈ Q.tuples} ≃ Hom P Q where
  toFun f := ⟨f.val, f.property⟩
  invFun f := ⟨f.toFun, f.map_tuple⟩
  left_inv := fun _ => rfl
  right_inv := fun _ => rfl

instance (P : Palette k V) (Q : Palette k W) : Fintype (Hom P Q) :=
  Fintype.ofEquiv _ (homFunctionEquiv P Q)

instance (P : Palette k V) (Q : Palette k W) : DecidableEq (Hom P Q) :=
  (homFunctionEquiv P Q).symm.decidableEq

end SingletonTransfer.Palette
