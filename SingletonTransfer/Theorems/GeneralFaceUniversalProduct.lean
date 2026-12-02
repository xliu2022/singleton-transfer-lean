module

public import SingletonTransfer.Theorems.HigherFaceProductSelector
public import SingletonTransfer.Palette.GeneralFaceSelectorScalars
public import SingletonTransfer.Palette.CoreAxisUniversalCompiler
public import SingletonTransfer.Palette.FaceUniversalOrdinal

/-! # A universal product at the manuscript bound 8 T choose(T,k) -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CoreAxis

open Palette

universe u v

attribute [local instance] Classical.propDecidable

theorem exists_general_face_universal_product_order
    (m q h : ℕ) (_hh : 1 ≤ h) (hkh : m + 3 ≤ h)
    (hq : generalFaceSelectorBound (m + 3) h ≤ q) :
    ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      ∀ t : ℕ, ∀ (_ : Nonempty (Fin t)), ∀ (_ : Nontrivial (Fin t)),
      ∀ (B : Fin t → Type u) [∀ i, Fintype (B i)] [∀ i, DecidableEq (B i)],
      ∀ (C : ProperFace (m + 3) (Fin n) → Type v)
        [∀ J, Fintype (C J)] [∀ J, Nonempty (C J)],
      ∀ P : ∀ i, CoreFacePalette (m + 2) (B i) (Fin n) C,
      ∀ l : ℕ, ∀ (_ : Nonempty (Fin l)), ∀ orders : Fin l → ℕ,
      ∀ F : ∀ a, KGraph (m + 3) (Fin (orders a)),
      ∀ (W : Fin t → Type) [∀ i, Fintype (W i)] [∀ i, DecidableEq (W i)],
      ∀ Q : ∀ i, KGraph (m + 3) (W i),
      ∀ core : ∀ i, KGraph.Embedding
        ((Q i).blowup (LinearChromatic.witnessOrder (m + 2) (q.choose 2))) (P i).core,
      (∀ i, (P i).aux.support.HasMinCodegree
        ((1 - directedGuardDeficit q) * n)) →
      (∀ i, (P i).aux.UniformCliqueMarginals (shadowSelectorLength h)) →
      (∀ a, orders a ≤ h) →
      (∀ i v E (hE : E ∈
        (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega)
          (general_face_selector_scalars (by omega) hkh hq).2.2.2.2).edges),
        (1 - directedGuardDeficit q) * n ≤ ((P i).links
          (Face.map (coreCloneMap (core i) v) ⟨E,
            (LinearChromatic.effectiveGraph (m + 2) (q.choose 2) (by omega)
              (general_face_selector_scalars (by omega) hkh hq).2.2.2.2).uniform E hE⟩)).card) →
      (∀ i, ¬ Nonempty (KGraph.JoinPartition F (Q i) (Fin q))) →
      ∃ H : ℕ, ∃ type : Fin H → Fin n, ∃ labels : Finset (Fin H) → FacePalette.Profile C,
        ¬ Nonempty (KGraph.JoinPartition F
          (KGraph.pi (fun i => (P i).realizationGraph type labels)) (Fin q)) := by
  obtain ⟨S, hradius, hkT, _, hc⟩ := general_face_selector_scalars (by omega) hkh hq
  have hTpos : 0 < shadowSelectorLength h := by omega
  obtain ⟨N, hN, hselect⟩ := exists_higher_face_product_selector_order.{0, u, v, 0, 0}
    m q h (shadowSelectorLength h) S.deficit_pos hradius S.error_pos
    S.total_capacity S.coverage S.section_error (by have := S.length_twice; omega)
    hTpos S.data_mass (S.data_lift.trans (by norm_num)) hc
  refine ⟨N, hN, ?_⟩
  intro n hn t instTNonempty instTNontrivial B instBFin instBDec C instCFin instCNonempty
    P l instLNonempty orders F W instWFin instWDec Q core hdegree hclique horder hlinks hout
  obtain ⟨Ncompiler, hcompiler⟩ := exists_universal_product_compiler P F (Fin q) hkh horder
  obtain ⟨H, type, labels, huniversal⟩ := FacePalette.exists_universal_ordinal (C := C) Ncompiler
  refine ⟨H, type, labels, ?_⟩
  intro hjoin
  obtain ⟨χ, hχ⟩ := (hcompiler (fun _ => Fin H) (fun _ => type) (fun _ => labels)
    (fun _ => huniversal)).2 hjoin
  obtain ⟨j, hj⟩ := hselect (Fin n) (by simpa only [Fintype.card_fin] using hn)
    t B (fun _ => C) P (Fin l) (fun a => Fin (orders a)) F
    (Classical.choice instLNonempty) W Q core
    (by simpa only [Fintype.card_fin] using hdegree) hclique
    (by simpa only [Fintype.card_fin] using horder)
    (by simpa only [Fintype.card_fin] using hlinks) χ hχ
  exact hout j hj

end SingletonTransfer.CoreAxis
