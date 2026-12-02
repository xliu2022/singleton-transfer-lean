module

public import SingletonTransfer.Palette.CoreAxisProjectionEmbedding

/-! # Universal palette realizations contain the actual finite product test graph -/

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
  {s N : ℕ} {C : ∀ i, ProperFace (s + 1) (A i) → Type z}
  {Z : Type y} [Fintype Z] [DecidableEq Z]
  {U : I → Type x} [∀ i, Fintype (U i)] [∀ i, DecidableEq (U i)]

theorem exists_embedding_in_universal_product
    (P : ∀ i, CoreFacePalette s (B i) (A i) (C i)) (H : KGraph (s + 1) Z)
    (type : Z → TypeSpace B A) (labels : Finset Z → Profiles C)
    (hvalid : ∀ E ∈ H.edges, ∃ p : Profiles C,
      E.image type ∈ (profileGraph P p).edges ∧ ∀ S ⊆ E, 2 ≤ S.card → labels S = p)
    (hN : Fintype.card Z ≤ N) (t : ∀ i, U i → A i)
    (cells : ∀ i, Finset (U i) → FacePalette.Profile (C i))
    (hU : ∀ i, FacePalette.Universal N (t i) (cells i)) :
    Nonempty (KGraph.Embedding H (KGraph.pi (fun i => (P i).realizationGraph (t i) (cells i)))) := by
  classical
  have hcard (i : I) : Fintype.card (AuxiliaryVertex type i) ≤ N :=
    (Fintype.card_subtype_le _).trans hN
  choose f ht hc using fun i => (hU i).on_finite (hcard i)
    (formalType type i) (formalLabels type labels i)
  let g (i : I) := (P i).realizationEmbedding (f i) (ht i) (hc i)
  let π (i : I) := formalHom P H type labels hvalid i
  refine ⟨KGraph.Embedding.intoPi (fun i => (g i).toHom.comp (π i)) ?_⟩
  intro a b hab
  obtain ⟨i, x, hx⟩ := (type a).property
  apply formalProjection_aux_separates type i a b
  · rw [hx]; rfl
  · exact (g i).injective (hab i)

end SingletonTransfer.CoreAxis
