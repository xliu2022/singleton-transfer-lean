module

public import SingletonTransfer.Palette.CoreAxisColouredCompiler
public import SingletonTransfer.Palette.GeneralFiniteRealization

/-!
# Executable universality order for the full coloured-pattern compiler

The finite predicate is evaluated in executable realizations. Its accepted
catalogue is equivalent to the mathematical catalogue, so the ordinary
natural-number definition below is exactly the order used by the proof.
-/

@[expose] public section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y x a b

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Fintype (C i J)] [∀ i J, DecidableEq (C i J)]
  {Q : Type y} [Fintype Q] [DecidableEq Q]
  (qType : Q → TypeSpace B A)
  (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
  {κ : Type x} [Fintype κ] {n : κ → ℕ}
  (F : ∀ a, KGraph (s + 1) (Fin (n a)))

def FiniteColouredPattern {b : ℕ} (G : KGraph (s + 1) (Fin b))
    (type : Fin b → Q) (labels : Finset (Fin b) → Profiles C) : Prop :=
  ∀ i E, E ∈ G.edges → E.image (formalProjection (qType ∘ type) i) ∈
    ((P i).finiteRealizationGraph (formalType (qType ∘ type) i)
      (formalLabels (qType ∘ type) labels i)).edges

instance {b : ℕ} (G : KGraph (s + 1) (Fin b))
    (type : Fin b → Q) (labels : Finset (Fin b) → Profiles C) :
    Decidable (FiniteColouredPattern qType P G type labels) := by
  unfold FiniteColouredPattern
  infer_instance

omit [Fintype I] [DecidableEq I] [Nonempty I] [Fintype Q] [DecidableEq Q] in
theorem finiteColouredPattern_iff {b : ℕ} (G : KGraph (s + 1) (Fin b))
    (type : Fin b → Q) (labels : Finset (Fin b) → Profiles C) :
    FiniteColouredPattern qType P G type labels ↔
      ColouredPattern P G (qType ∘ type) labels := by
  simp only [FiniteColouredPattern, ColouredPattern, CoreFacePalette.finiteRealizationGraph_eq]

abbrev ComputedColouredPattern {b : ℕ} (G : KGraph (s + 1) (Fin b)) :=
  {d : ColouredDecoration (C := C) (Q := Q) b // FiniteColouredPattern qType P G d.1 d.2}

abbrev ComputedColouredCatalogue :=
  ComputedColouredPattern qType P (TypedFaceRule.singleEdge (s + 1)) ⊕
    Σ a, ComputedColouredPattern qType P (F a)

def computedColouredPatternEquiv {b : ℕ} (G : KGraph (s + 1) (Fin b)) :
    ComputedColouredPattern qType P G ≃ AcceptedColouredPattern qType P G where
  toFun d := ⟨d.val, (finiteColouredPattern_iff qType P G d.val.1 d.val.2).mp d.property⟩
  invFun d := ⟨d.val, (finiteColouredPattern_iff qType P G d.val.1 d.val.2).mpr d.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

def computedColouredCatalogueEquiv :
    ComputedColouredCatalogue qType P F ≃ ColouredCatalogue qType P F :=
  Equiv.sumCongr (computedColouredPatternEquiv qType P _)
    (Equiv.sigmaCongrRight fun a => computedColouredPatternEquiv qType P (F a))

/-- A total executable integer, determined only by the finite input. -/
def colouredUniversalOrder (R : Type a) [Fintype R] (H : ℕ) : ℕ :=
  Fintype.card Q * (Fintype.card (Option R) * H *
    FiniteCSP.liftOrder (H + 1)
      (Fintype.card Q * (Fintype.card (Option R) * H) +
        Fintype.card (ComputedColouredCatalogue qType P F) * (H + 1))
      (Fintype.card (Option R)))

omit [Nonempty I] [DecidableEq Q] in
theorem colouredUniversalOrder_eq (R : Type a) [Fintype R] (H : ℕ) :
    colouredUniversalOrder qType P F R H =
      Fintype.card (ColouredCompilerVertex (H := H) qType P F R) := by
  have hc := Fintype.card_congr (computedColouredCatalogueEquiv qType P F)
  simp only [colouredUniversalOrder, ColouredCompilerVertex, TypedPattern.Vertex,
    Fintype.card_prod, Fintype.card_fin, TypedPattern.rowOrder, TypedPattern.baseOrder,
    TypedPattern.Base, Fintype.card_sum, hc]

/-- The computed order has the full compiler property from Lemma 4.21. -/
theorem colouredUniversalOrder_spec [∀ i J, Nonempty (C i J)]
    (R : Type a) [Fintype R] {H : ℕ} (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H)
    (U : I → Type b) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
    (t : ∀ i, U i → A i) (cells : ∀ i, Finset (U i) → FacePalette.Profile (C i))
    (hU : ∀ i, FacePalette.Universal (colouredUniversalOrder qType P F R H) (t i) (cells i)) :
    Nonempty (KGraph.Embedding (colouredCompilerGraph qType P F R hs hn)
      (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i)))) ∧
    (Nonempty (KGraph.JoinPartition F
      (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i))) R) →
      ∃ χ : Q → Option R, ColouredAdmissible qType P F χ) := by
  classical
  obtain ⟨labels, hlabels⟩ := exists_coloured_compiler_labels qType P F R hs hn
  obtain ⟨e⟩ := hlabels.embedding_in_universal_product
    (le_of_eq (colouredUniversalOrder_eq qType P F R H).symm) t cells hU
  refine ⟨⟨e⟩, ?_⟩
  rintro ⟨J⟩
  exact colouredCompiler_forces_admissible qType P F R hs hn (J.comap e)

end SingletonTransfer.CoreAxis
