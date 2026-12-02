module

public import SingletonTransfer.Theorems.EffectiveDirectedSingleton
public import SingletonTransfer.Constructions.EffectiveDirectedNormalization

/-! The executable directed singleton with canonical encodings of every input colour. -/

@[expose] public section

namespace SingletonTransfer.Palette

universe u v
variable {ι : Type u} [Fintype ι] [Nonempty ι] [Encodable ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, Encodable (C i)]

def encodedDirectedSingleton (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty)
    (q h : ℕ) (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) : FinitePalette 3 :=
  (EffectiveDirectedNormalization.variableFamily F hR hF).directedSingleton q h hh hq
    (fun j => hsize ((MixedTree.encodedEquivFin ι).symm j))

theorem encodedDirectedSingleton_spec (F : ∀ i, Palette 3 (C i))
    (hR : ∀ i, (F i).Rainbow) (hF : ∀ i, (F i).tuples.Nonempty)
    (q h : ℕ) (hh : 1 ≤ h) (hq : 2^100*h^8 ≤ q)
    (hsize : ∀ i, Fintype.card (C i) ≤ h) :
    let P := (encodedDirectedSingleton F hR hF q h hh hq hsize).palette
    P.Rainbow ∧ P.tuples.Nonempty ∧
      DirectedDensity.density (fun _ : Unit => P) = psi q (DirectedDensity.density F) ∧
      ¬ Nonempty (JoinPartition F P (Fin q)) := by
  let B := EffectiveDirectedNormalization.variableFamily F hR hF
  have hB := B.directedSingleton_spec q h hh hq
    (fun j => hsize ((MixedTree.encodedEquivFin ι).symm j))
  refine ⟨hB.1,hB.2.1,?_,?_⟩
  · exact hB.2.2.1.trans (congrArg (psi q)
      (EffectiveDirectedNormalization.density_variableFamily F hR hF))
  · exact EffectiveDirectedNormalization.outside_original_of_encoded F hR hF _ q hB.2.2.2

end SingletonTransfer.Palette
