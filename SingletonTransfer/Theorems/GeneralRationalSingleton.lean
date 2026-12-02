module

public import SingletonTransfer.Theorems.GeneralFaceCatalogueProduct
public import SingletonTransfer.Density.RationalFamilyTransformation
public import SingletonTransfer.Density.FullBlockCodegreeIdentity

/-!
# The rational singleton theorem with the manuscript's exact threshold

The size parameter is the largest input order. The threshold is exactly
`8 T (T.choose k)` with `T = 2^20 h^2`. One output works simultaneously
for every test system with one free coordinate and for minimum codegree.
-/

@[expose] public section

namespace SingletonTransfer

open KGraph TestDensity

def largestInputOrder {l : ℕ} (orders : Fin l → ℕ) : ℕ :=
  Finset.univ.sup orders

theorem inputOrder_le_largest {l : ℕ} (orders : Fin l → ℕ) (a : Fin l) :
    orders a ≤ largestInputOrder orders := Finset.le_sup (Finset.mem_univ a)

def manuscriptRationalSingletonBound {l : ℕ} (k : ℕ) (orders : Fin l → ℕ) : ℕ :=
  Palette.generalFaceSelectorBound k (largestInputOrder orders)

theorem exists_rational_singleton_manuscript_bound
    {k l q : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph k (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty)
    (hq : manuscriptRationalSingletonBound k orders ≤ q) :
    ∃ v : ℕ, ∃ G : KGraph k (Fin v), G.edges.Nonempty ∧
      ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      (∀ S : TestSystem k, (S.biUnion id).card = k - 1 →
        density (fun _ : Unit => G) S = psi q (density F S)) ∧
      GeneralCodegreeDensity.density (fun _ : Unit => G) =
        psi q (GeneralCodegreeDensity.density F) := by
  classical
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let h := largestInputOrder orders
  have hkh : m + 3 ≤ h := by
    let a : Fin l := ⟨0, hl⟩
    obtain ⟨e, he⟩ := hF a
    have hecard := Finset.card_le_univ e
    rw [(F a).uniform e he, Fintype.card_fin] at hecard
    exact hecard.trans (inputOrder_le_largest orders a)
  let A := MixedTree.iterate (FiniteEdgeFamily.ofOrdinalFamily orders F hl hF) (by omega) q
  obtain ⟨hidentity, houtside⟩ := MixedTree.ordinal_iterate_properties orders F hl hF (by omega) q
  obtain ⟨v, G, hG, hout, hden⟩ := exists_general_face_singleton_of_family
    m q h l hl orders F hF (by omega) hkh
    (inputOrder_le_largest orders) hq A houtside hidentity
  refine ⟨v, G, hG, hout, ?_, ?_⟩
  · intro S hS
    exact hden S (by simpa only [show m + 3 - 1 = m + 2 by omega] using hS)
  · let f : Fin (m + 3) := ⟨0, by omega⟩
    rw [GeneralCodegreeDensity.density_eq_fullBlock (fun _ : Unit => hG) f,
      GeneralCodegreeDensity.density_eq_fullBlock hF f]
    apply hden
    simp only [TestSystem.fullBlock, Finset.singleton_biUnion, id_eq,
      Finset.card_erase_of_mem (Finset.mem_univ f), Finset.card_univ, Fintype.card_fin]
    omega

end SingletonTransfer
