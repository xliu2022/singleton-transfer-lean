module

public import SingletonTransfer.Palette.SingleCoreAxisCompiler
public import SingletonTransfer.Palette.EffectiveFaceUniversalRealization

/-!
# Computed realizations of an entire finite face-palette list

The common compiler order and all finite realizations are ordinary
executable definitions. Alphabet sizes and auxiliary orders may vary
between factors. The output uses exactly the manuscript axis type space.
-/

@[expose] public section

namespace SingletonTransfer.SingleCoreAxis

universe u v w z y x a

set_option maxHeartbeats 1000000

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)] [∀ i, Encodable (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Fintype (C i J)] [∀ i J, DecidableEq (C i J)]
  [∀ i J, Encodable (C i J)] [∀ i J, Nonempty (C i J)]
  {κ : Type y} [Fintype κ] {n : κ → ℕ}
  (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
  (F : ∀ a, KGraph (s + 1) (Fin (n a))) (R : Type x) [Fintype R] (H : ℕ)

def computedAuxiliaryOrder (i : I) : ℕ :=
  FacePalette.effectiveUniversalOrder (C := C i) (universalOrder P F R H)

def computedAuxiliaryType (i : I) : Fin (computedAuxiliaryOrder P F R H i) → A i :=
  FacePalette.effectiveUniversalType (C := C i) (universalOrder P F R H)

def computedAuxiliaryCells (i : I) :
    Finset (Fin (computedAuxiliaryOrder P F R H i)) → FacePalette.Profile (C i) :=
  FacePalette.effectiveUniversalCells (FacePalette.defaultProfile (C := C i))
    (universalOrder P F R H)

def computedRealization (i : I) :
    KGraph (s + 1) (B i ⊕ Fin (computedAuxiliaryOrder P F R H i)) :=
  (P i).finiteRealizationGraph (computedAuxiliaryType P F R H i) (computedAuxiliaryCells P F R H i)

def computedRealizationProduct :
    KGraph (s + 1) (∀ i, B i ⊕ Fin (computedAuxiliaryOrder P F R H i)) :=
  KGraph.finiteProduct (computedRealization P F R H)

omit [Nonempty I] in
theorem computedAuxiliary_universal (i : I) :
    FacePalette.Universal (universalOrder P F R H)
      (computedAuxiliaryType P F R H i) (computedAuxiliaryCells P F R H i) :=
  FacePalette.effectiveUniversalCells_spec (FacePalette.defaultProfile (C := C i)) _

/-- The finite list determines concrete realizations and a test graph
embedding; every product partition gives full coloured type admissibility. -/
theorem computedRealizationProduct_spec (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    Nonempty (KGraph.Embedding (CoreAxis.colouredCompilerGraph toAmbient P F R hs hn)
      (computedRealizationProduct P F R H)) ∧
    (Nonempty (KGraph.JoinPartition F (computedRealizationProduct P F R H) R) →
      ∃ χ : TypeSpace B A → Option R,
        CoreAxis.ColouredAdmissible toAmbient P F χ ∧ Admissible P F χ) := by
  have h := universalOrder_spec P F R hs hn
    (fun i => Fin (computedAuxiliaryOrder P F R H i))
    (computedAuxiliaryType P F R H) (computedAuxiliaryCells P F R H)
    (computedAuxiliary_universal P F R H)
  have he : computedRealizationProduct P F R H =
      KGraph.pi (fun i => (P i).realizationGraph
        (computedAuxiliaryType P F R H i) (computedAuxiliaryCells P F R H i)) := by
    rw [computedRealizationProduct, KGraph.finiteProduct_eq_pi]
    congr 1
    funext i
    exact CoreFacePalette.finiteRealizationGraph_eq (P i) _ _
  rw [he]
  exact h

end SingletonTransfer.SingleCoreAxis
