module

public import SingletonTransfer.Density.FullBlockCodegreeIdentity
public import SingletonTransfer.Density.TestHomomorphism
public import SingletonTransfer.Density.TestFamilyTransport

/-! Minimum-codegree forcing for finite forbidden families, and the
homomorphism comparison justified by actual blow-up supersaturation. -/

@[expose] public section

namespace SingletonTransfer.GeneralCodegreeDensity

open KGraph

universe u v w z
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

theorem density_le_of_surplus_forcing (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {a : ℝ}
    (h : ∀ d : ℝ, a < d → d ≤ 1 → ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n),
        G.HasMinCodegree (d*n) → ¬ FreeFamily F G) : density F ≤ a := by
  apply density_le hF
  intro d hd
  by_contra hle
  obtain ⟨N,hN⟩ := h d (lt_of_not_ge hle) hd.2.1
  obtain ⟨n,hn,G,hfree,hG⟩ := hd.2.2 N
  exact hN n hn G hG hfree

theorem density_le_of_homs [Fintype ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    {J : Type w} {D : J → Type z} [∀ j, Fintype (D j)] [∀ j, DecidableEq (D j)]
    (F : ∀ i, KGraph k (C i)) (B : ∀ j, KGraph k (D j))
    (hk : 3 ≤ k) (hF : ∀ i, (F i).edges.Nonempty) (hB : ∀ j, (B j).edges.Nonempty)
    (hmap : ∀ i, ∃ j, Nonempty (Hom (B j) (F i))) : density B ≤ density F := by
  classical
  let e (i : ι) := Fintype.equivFin (C i)
  let A (i : ι) := (F i).relabel (e i)
  have hA (i : ι) : (A i).edges.Nonempty := by
    obtain ⟨E,hE⟩ := hF i
    exact ⟨_, ((F i).relabelEmbedding (e i)).map_edge E hE⟩
  have hm (i : ι) : ∃ j, Nonempty (Hom (B j) (A i)) := by
    obtain ⟨j,⟨g⟩⟩ := hmap i
    exact ⟨j,⟨((F i).relabelEmbedding (e i)).toHom.comp g⟩⟩
  let f : Fin k := ⟨0,by omega⟩
  rw [density_eq_fullBlock hB f, density_eq_fullBlock hF f]
  have ht := TestDensity.density_le_of_homs A B hk hA hB hm (TestSystem.fullBlock f)
  simpa only [A, TestDensity.density_relabel_source_eq] using ht

end SingletonTransfer.GeneralCodegreeDensity
