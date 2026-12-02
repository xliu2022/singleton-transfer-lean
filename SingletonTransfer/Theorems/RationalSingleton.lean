module

public import SingletonTransfer.Theorems.HigherFaceCatalogueProduct
public import SingletonTransfer.Density.RationalFamilyTransformation
public import SingletonTransfer.Density.FullBlockCodegreeIdentity

/-!
# The simultaneous rational finite-family-to-singleton theorem in every uniformity

One actual finite simple hypergraph realizes the rational transform for
every coordinate-test system whose union has one free coordinate. The same
output has the corresponding minimum-codegree density and lies outside
the actual finite-family join class.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open KGraph TestDensity

def rationalSingletonBound {l : ℕ} (k : ℕ) (orders : Fin l → ℕ) : ℕ :=
  Palette.higherFaceSelectorBound k (max k (FiniteEdgeFamily.commonOrder orders))

theorem exists_rational_singleton
    {k l q : ℕ} (hk : 3 ≤ k) (hl : 0 < l) (orders : Fin l → ℕ)
    (F : ∀ a, KGraph k (Fin (orders a))) (hF : ∀ a, (F a).edges.Nonempty)
    (hq : rationalSingletonBound k orders ≤ q) :
    ∃ v : ℕ, ∃ G : KGraph k (Fin v), G.edges.Nonempty ∧
      ¬ Nonempty (JoinPartition F G (Fin q)) ∧
      (∀ S : TestSystem k, (S.biUnion id).card = k - 1 →
        density (fun _ : Unit => G) S = psi q (density F S)) ∧
      GeneralCodegreeDensity.density (fun _ : Unit => G) =
        psi q (GeneralCodegreeDensity.density F) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 3 := ⟨k - 3, by omega⟩
  let A := MixedTree.iterate (FiniteEdgeFamily.ofOrdinalFamily orders F hl hF) (by omega) q
  obtain ⟨hidentity, houtside⟩ := MixedTree.ordinal_iterate_properties orders F hl hF (by omega) q
  have horder (a : Fin l) : orders a ≤ max (m + 3) (FiniteEdgeFamily.commonOrder orders) :=
    (FiniteEdgeFamily.le_commonOrder orders a).trans (Nat.le_max_right _ _)
  obtain ⟨v, G, hG, hout, hden⟩ := exists_higher_face_singleton_of_family
    m q (max (m + 3) (FiniteEdgeFamily.commonOrder orders)) l hl orders F hF
    (by omega) (Nat.le_max_left _ _) horder hq A houtside hidentity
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
