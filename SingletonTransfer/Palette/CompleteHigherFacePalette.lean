module

public import SingletonTransfer.Palette.HigherFaceCliqueMarginals
public import SingletonTransfer.Weighted.UniformInjectionSampling
public import SingletonTransfer.Palette.CountsUniformProjection
public import SingletonTransfer.Hypergraph.GeneralCodegree
public import SingletonTransfer.Weighted.SupportedCoupling

/-! # A concrete complete face palette with exact uniform colored-clique marginals -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.FacePalette

open Finset WeightedKernel Reduced.Sampling
open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

variable {k T : ℕ} {A : Type u} [Fintype A] [DecidableEq A]
  {C : ProperFace k A → Type v} [∀ J, Fintype (C J)] [∀ J, Nonempty (C J)]

def complete : FacePalette k A C where
  allowed _ := univ

theorem complete_isClique (U : Finset A) : (complete (C := C)).IsClique U :=
  ⟨fun _J => Classical.choice inferInstance, fun _ _ => mem_univ _⟩

theorem mem_complete_support (E : Finset A) :
    E ∈ (complete (C := C)).support.edges ↔ E.card = k := by
  constructor
  · exact (complete (C := C)).support.uniform E
  · intro hE
    exact ((complete (C := C)).mem_support ⟨E, hE⟩).mpr
      ((complete_isClique (C := C) E).support ⟨E, hE⟩ (Subset.refl E))

theorem complete_support_minCodegree :
    (complete (C := C)).support.HasMinCodegree ((Fintype.card A : ℝ) - (k - 1 : ℕ)) := by
  intro U hU
  have hk : U.card = k - 1 := by omega
  have he : (complete (C := C)).support.neighbors U = Uᶜ := by
    ext a
    rw [mem_compl]
    constructor
    · exact KGraph.neighbor_not_mem hU
    · intro ha
      apply KGraph.mem_neighbors.mpr
      apply (mem_complete_support _).mpr
      rw [card_insert_of_notMem ha]
      exact hU
  have hcard : U.card ≤ Fintype.card A := card_le_univ U
  rw [KGraph.codegree, he, card_compl, Nat.cast_sub hcard, hk]

theorem complete_uniformCliqueMarginals (hT : T ≤ Fintype.card A) :
    (complete (C := C)).UniformCliqueMarginals T := by
  classical
  let instInj : Nonempty (Fin T ↪ A) := Function.Embedding.nonempty_of_card_le
    (by simpa only [Fintype.card_fin] using hT)
  let ν := Palette.pushWeight (fun f : Fin T ↪ A => (f : Fin T → A)) (uniformWeight (Fin T ↪ A))
  refine ⟨ν, isProbabilityWeight_uniformWeight.pushWeight _, ?_, ?_⟩
  · intro t ht
    obtain ⟨f, rfl⟩ := WeightedChannel.exists_preimage_of_pushWeight_ne_zero
      (fun f : Fin T ↪ A => (f : Fin T → A)) (uniformWeight (Fin T ↪ A)) t ht
    exact (mem_cliqueTuples _ _).mpr ⟨f.injective, complete_isClique _⟩
  · intro d a
    have hp : Palette.pushWeight (fun t : Fin T → A => t d) ν = uniformWeight A := by
      change Palette.pushWeight (fun t : Fin T → A => t d)
        (Palette.pushWeight (fun f : Fin T ↪ A => (f : Fin T → A))
          (uniformWeight (Fin T ↪ A))) = uniformWeight A
      rw [← Palette.pushWeight_comp]
      exact pushWeight_injection_evaluation d
    have hv := congrFun hp a
    simpa only [Palette.pushWeight, sum_filter] using hv

end SingletonTransfer.FacePalette
