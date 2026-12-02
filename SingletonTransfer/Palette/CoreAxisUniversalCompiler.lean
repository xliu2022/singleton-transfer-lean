module

public import SingletonTransfer.Palette.CoreAxisProfileCompiler
public import SingletonTransfer.Palette.CoreAxisUniversalEmbedding

/-! # The finite compiler for actual pinned universal face-palette realizations -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Finset

universe u v w z y x

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [DecidableEq I] [Nonempty I]
  {B : I → Type v} {A : I → Type w}
  [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)]
  [∀ i, Fintype (A i)] [∀ i, DecidableEq (A i)]
  {s H : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  [∀ i J, Fintype (C i J)] [∀ i J, Nonempty (C i J)]
  {κ : Type y} [Fintype κ] {n : κ → ℕ}

theorem exists_universal_product_compiler
    (P : ∀ i, CoreFacePalette s (B i) (A i) (C i))
    (F : ∀ a, KGraph (s + 1) (Fin (n a))) (R : Type*) [Fintype R]
    (hs : s + 1 ≤ H) (hn : ∀ a, n a ≤ H) :
    ∃ N : ℕ, ∀ (U : I → Type x) [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]
      (t : ∀ i, U i → A i) (cells : ∀ i, Finset (U i) → FacePalette.Profile (C i)),
      (∀ i, FacePalette.Universal N (t i) (cells i)) →
      Nonempty (KGraph.Embedding (compilerGraph P F R hs hn)
        (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i)))) ∧
      (Nonempty (KGraph.JoinPartition F
        (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i))) R) →
        ∃ χ : TypeSpace B A → Option R, Admissible P F χ) := by
  classical
  obtain ⟨labels, hlabels⟩ := exists_compiler_edge_profiles P F R hs hn
  refine ⟨Fintype.card (CompilerVertex (H := H) P F R), ?_⟩
  intro U instFin instDec t cells hU
  obtain ⟨e⟩ := exists_embedding_in_universal_product P (compilerGraph P F R hs hn)
    Prod.fst labels hlabels (le_refl _) t cells hU
  refine ⟨⟨e⟩, ?_⟩
  rintro ⟨J⟩
  exact compiler_forces_admissible P F R hs hn (J.comap e)

end SingletonTransfer.CoreAxis
