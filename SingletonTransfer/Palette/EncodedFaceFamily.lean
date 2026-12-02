module

public import SingletonTransfer.Palette.FaceFamily
public import SingletonTransfer.Palette.EncodedCatalogue

/-! Explicit finite encodings retain every ordering and every face of the source family. -/

@[expose] public section

namespace SingletonTransfer.Palette.FaceFamily

universe u v

@[instance_reducible] def finiteEquivEncoding (A : Type u) (B : Type v)
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    [Encodable A] [Encodable B] : Encodable (A ≃ B) :=
  Encodable.ofEquiv {p : (A → B) × (B → A) //
    (∀ x, p.2 (p.1 x) = x) ∧ ∀ y, p.1 (p.2 y) = y}
    { toFun := fun e => ⟨(e,e.symm),e.left_inv,e.right_inv⟩
      invFun := fun p => ⟨p.val.1,p.val.2,p.property.1,p.property.2⟩
      left_inv := fun e => by cases e; rfl
      right_inv := fun p => by cases p; rfl }

variable {k : ℕ} {ι : Type u} {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
  [Encodable ι] [∀ i, Encodable (C i)]

instance encodedIndex (F : ∀ i, KGraph k (C i)) : Encodable (Index F) := by
  let (i : ι) : Encodable (C i ≃ Fin (Fintype.card (C i))) := finiteEquivEncoding _ _
  unfold Index
  infer_instance

instance encodedColor (F : ∀ i, KGraph k (C i)) (j : Index F) : Encodable (Color F j) := by
  unfold Color Face
  infer_instance

end SingletonTransfer.Palette.FaceFamily
