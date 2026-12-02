module

public import SingletonTransfer.Theorems.GeneralEffectiveCatalogueProduct
public import SingletonTransfer.Theorems.GeneralRationalSingleton

/-!
# An executable rational singleton at the manuscript threshold

The input is an actual finite family of labelled hypergraphs. The output
contains its finite vertex count and its complete edge set. Every search
uses decidable finite tests; its termination proof is erased at runtime.
-/

@[expose] public section

namespace SingletonTransfer

open KGraph TestDensity Palette

theorem rank_le_largestInputOrder {k l : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph k (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty) :
    k ≤ largestInputOrder orders := by
  let a : Fin l := ⟨0, hl⟩
  obtain ⟨e, he⟩ := hF a
  have hecard := Finset.card_le_univ e
  rw [(F a).uniform e he, Fintype.card_fin] at hecard
  exact hecard.trans (inputOrder_le_largest orders a)

def rationalSingletonAlgorithmRank {m l q : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty)
    (hq : manuscriptRationalSingletonBound (m + 3) orders ≤ q) :
    Σ v : ℕ, KGraph (m + 3) (Fin v) := by
  let h := largestInputOrder orders
  have hkh : m + 3 ≤ h := rank_le_largestInputOrder hl orders F hF
  have hc : 1 ≤ q.choose 2 :=
    (general_face_selector_scalars (by omega) hkh hq).2.2.2.2
  let A := MixedTree.iterate (FiniteEdgeFamily.ofOrdinalFamily orders F hl hF) (by omega) q
  have houtside := (MixedTree.ordinal_iterate_properties orders F hl hF (by omega) q).2
  exact GeneralSingletonSearch.graph hl orders F (by omega) hkh
    (inputOrder_le_largest orders) hq A hc houtside

theorem rationalSingletonAlgorithmRank_spec {m l q : ℕ} (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph (m + 3) (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty)
    (hq : manuscriptRationalSingletonBound (m + 3) orders ≤ q) :
    let G := (rationalSingletonAlgorithmRank hl orders F hF hq).2
    G.edges.Nonempty ∧ ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      (∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
        density (fun _ : Unit => G) S = psi q (density F S)) ∧
      GeneralCodegreeDensity.density (fun _ : Unit => G) =
        psi q (GeneralCodegreeDensity.density F) := by
  classical
  let h := largestInputOrder orders
  have hkh : m + 3 ≤ h := rank_le_largestInputOrder hl orders F hF
  have hc : 1 ≤ q.choose 2 :=
    (general_face_selector_scalars (by omega) hkh hq).2.2.2.2
  let A := MixedTree.iterate (FiniteEdgeFamily.ofOrdinalFamily orders F hl hF) (by omega) q
  obtain ⟨hidentity, houtside⟩ := MixedTree.ordinal_iterate_properties orders F hl hF (by omega) q
  have hs := GeneralSingletonSearch.graph_spec hl orders F hF (by omega) hkh
    (inputOrder_le_largest orders) hq A hc houtside hidentity
  change let G := (rationalSingletonAlgorithmRank hl orders F hF hq).2
    G.edges.Nonempty ∧ ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      (∀ S : TestSystem (m + 3), (S.biUnion id).card = m + 2 →
        density (fun _ : Unit => G) S = psi q (density F S)) at hs
  obtain ⟨hG, hout, hden⟩ := hs
  refine ⟨hG, hout, hden, ?_⟩
  let G := (rationalSingletonAlgorithmRank hl orders F hF hq).2
  let f : Fin (m + 3) := ⟨0, by omega⟩
  rw [GeneralCodegreeDensity.density_eq_fullBlock (fun _ : Unit => hG) f,
    GeneralCodegreeDensity.density_eq_fullBlock hF f]
  apply hden
  simp only [TestSystem.fullBlock, Finset.singleton_biUnion, id_eq,
    Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin]
  omega

/-- The actual finite output, uniformly for every rank at least three. -/
def rationalSingletonAlgorithm {k l q : ℕ} (hk : 3 ≤ k) (hl : 0 < l)
    (orders : Fin l → ℕ) (F : ∀ a, KGraph k (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty)
    (hq : manuscriptRationalSingletonBound k orders ≤ q) : Σ v : ℕ, KGraph k (Fin v) :=
  match k, hk, F, hF, hq with
  | 0, hk, _, _, _ => False.elim (by omega)
  | 1, hk, _, _, _ => False.elim (by omega)
  | 2, hk, _, _, _ => False.elim (by omega)
  | _ + 3, _, F, hF, hq => rationalSingletonAlgorithmRank hl orders F hF hq

theorem rationalSingletonAlgorithm_spec {k l q : ℕ} (hk : 3 ≤ k) (hl : 0 < l)
    (orders : Fin l → ℕ) (F : ∀ a, KGraph k (Fin (orders a)))
    (hF : ∀ a, (F a).edges.Nonempty)
    (hq : manuscriptRationalSingletonBound k orders ≤ q) :
    let G := (rationalSingletonAlgorithm hk hl orders F hF hq).2
    G.edges.Nonempty ∧ ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      (∀ S : TestSystem k, (S.biUnion id).card = k - 1 →
        density (fun _ : Unit => G) S = psi q (density F S)) ∧
      GeneralCodegreeDensity.density (fun _ : Unit => G) =
        psi q (GeneralCodegreeDensity.density F) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  exact rationalSingletonAlgorithmRank_spec hl orders F hF hq

end SingletonTransfer
