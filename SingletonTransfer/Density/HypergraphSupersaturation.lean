module

public import SingletonTransfer.Density.HypergraphRemoval
public import SingletonTransfer.Density.TestSupersaturation

/-!
# Unconditional finite-family removal and coordinate-test supersaturation

The actual all-rank removal theorem discharges every removal premise.
The output counts are injective copies on the entire source vertex types.
-/

@[expose] public section

namespace SingletonTransfer

universe u v

variable {k : ℕ} {ι : Type u} [Fintype ι] {C : ι → Type v}
  [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

theorem KGraph.familyRemoval (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) : KGraph.FamilyRemoval F := by
  apply KGraph.familyRemoval_of_canonical_removal F
  intro i
  exact KGraph.removal ((F i).relabel (Fintype.equivFin (C i))) hk ((hF i).image _)

theorem TestDensity.exists_supersaturation (F : ∀ i, KGraph k (C i)) (hk : 3 ≤ k)
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) {d : ℝ}
    (hd : TestDensity.density F S < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n), G.TestDense S d η →
        ∃ i, δ * (n : ℝ) ^ Fintype.card (C i) <
          ((KGraph.embeddingFunctions (F i) G).card : ℝ) :=
  TestDensity.exists_supersaturation_of_familyRemoval F hF
    (KGraph.familyRemoval F hk hF) S hd hd1

end SingletonTransfer
