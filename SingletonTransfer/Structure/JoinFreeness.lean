module

public import SingletonTransfer.Structure.ForbiddenProduct
public import SingletonTransfer.Structure.JoinPalette

/-! # Every canonical join over hom-free data avoids the exact manuscript graph -/

@[expose] public section

namespace SingletonTransfer.Structure

open KGraph Palette

universe u v w z
variable {k q : ℕ} {ι : Type u} {C : ι → Type v}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- Collapsing each root class and composing maps proves actual homomorphism-freeness. -/
theorem canonicalJoin_not_hom_forbiddenGraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k) (hq : forbiddenThreshold k C ≤ q)
    {D : Type w} [Fintype D] [DecidableEq D] (B : KGraph k D)
    (hB : HomFreeFamily F B) (R : Fin q → Type z)
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    ¬ Nonempty (KGraph.Hom (forbiddenGraph F hF hk q hq) (canonicalJoin B R)) := by
  rintro ⟨f⟩
  have hD := (homFreeFamily_iff_deficient F B).mp hB
  exact forbiddenGraph_palette_not_hom_to_rootClass F hF hk q hq
    (B.toPalette.rootExtension q) (hD.rootExtension q)
    ⟨(canonicalJoin_paletteHom (R := R) B).comp f.toPalette⟩

/-- In particular, no injective copy of the exact forbidden graph is present. -/
theorem canonicalJoin_not_embedding_forbiddenGraph (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k) (hq : forbiddenThreshold k C ≤ q)
    {D : Type w} [Fintype D] [DecidableEq D] (B : KGraph k D)
    (hB : HomFreeFamily F B) (R : Fin q → Type z)
    [∀ i, Fintype (R i)] [∀ i, DecidableEq (R i)] :
    ¬ Nonempty (KGraph.Embedding (forbiddenGraph F hF hk q hq) (canonicalJoin B R)) := by
  rintro ⟨f⟩
  exact canonicalJoin_not_hom_forbiddenGraph F hF hk hq B hB R ⟨f.toHom⟩

end SingletonTransfer.Structure
