module

public import SingletonTransfer.Density.Test

/-!
# Empty coordinate tests recover ordinary Turán density

The finite definitions use different normalizations. The existing collision
bound bridges `k! |E| / n^k` and `|E| / choose(n,k)`, with an error absorbed
by the arbitrary positive tolerance in coordinate-test density.
-/

@[expose] public section

namespace SingletonTransfer.TestDensity

universe u v
variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- Ordinary-density witnesses satisfy the empty-test condition once the
normalization error is absorbed by the chosen positive tolerance. -/
theorem realizable_empty_of_ordinary {F : ∀ i, KGraph k (C i)} {d : ℝ}
    (h : OrdinaryDensity.realizable F d) : realizable F ∅ d := by
  intro η hη N
  obtain ⟨M, hM⟩ := exists_nat_gt ((k.choose 2 : ℝ) / η)
  obtain ⟨n, hn, G, hfree, hG⟩ := h (max N (max k (max M 1)))
  have hnN : N ≤ n := (le_max_left _ _).trans hn
  have hnk : k ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hnM : M ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hn1 : 1 ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hnNat : 0 < n := by omega
  have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hnNat
  have hncard : 0 < Fintype.card (Fin n) := by simpa using hnNat
  have hcollision : (k.choose 2 : ℝ) / n ≤ η := by
    apply (div_le_iff₀ hnpos).mpr
    have hlt := (div_lt_iff₀ hη).mp hM
    have hcast : (M : ℝ) ≤ n := by exact_mod_cast hnM
    nlinarith
  refine ⟨n, hnN, G, hfree, ?_⟩
  apply (G.testDense_empty_iff_uniformValue hncard d η).mpr
  have herr := G.edgeDensity_sub_choose_div_le_uniformValue hncard (by simpa using hnk)
  simp only [Fintype.card_fin] at herr
  linarith

/-- The empty test system has exactly the usual ordinary Turán density. -/
theorem density_empty_eq_ordinary {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) : density F ∅ = OrdinaryDensity.density F := by
  apply le_antisymm (density_le_ordinary hF ∅)
  apply OrdinaryDensity.density_le hF
  intro d hd
  exact le_density ⟨hd.1, hd.2.1, realizable_empty_of_ordinary hd.2.2⟩

end SingletonTransfer.TestDensity
