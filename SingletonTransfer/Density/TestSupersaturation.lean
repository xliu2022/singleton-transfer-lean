module

public import SingletonTransfer.Density.FamilyRemoval
public import SingletonTransfer.Density.TestEdits

/-!
# Actual test-density supersaturation from proved finite-family removal

The entire copy count includes isolated vertices.  Deleting at most
`η*/(2k!) n^k` unordered edges preserves the test density at error `η*`.
-/

@[expose] public section

namespace SingletonTransfer.TestDensity

open KGraph

universe u v

variable {k : ℕ} {ι : Type u} [Fintype ι] {h : ι → ℕ}

theorem exists_supersaturation_of_familyRemoval
    {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hremoval : FamilyRemoval F) (S : TestSystem k) {d : ℝ}
    (hd : density F S < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n), G.TestDense S d η →
        ∃ i, δ * (n : ℝ) ^ Fintype.card (C i) <
          ((embeddingFunctions (F i) G).card : ℝ) := by
  have hd0 : 0 ≤ d := (density_nonneg hF S).trans hd.le
  obtain ⟨η₀, hη₀, N₀, hforce⟩ := eventually_embeds hd0 hd1 hd
  let ε := η₀ / (2 * (k.factorial : ℝ))
  have hfact : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr (Nat.factorial_pos k)
  have hε : 0 < ε := div_pos hη₀ (mul_pos (by norm_num) hfact)
  obtain ⟨δ, hδ, N₁, hremove⟩ := hremoval ε hε
  refine ⟨η₀ / 2, half_pos hη₀, δ, hδ, max 1 (max N₀ N₁), by omega, ?_⟩
  intro n hn G hG
  by_contra hsmall
  push Not at hsmall
  obtain ⟨G₀, _, hfree, hedit⟩ := hremove n (by omega) G hsmall
  have hclean := hG.of_edge_deletions (H := G₀)
    (by simpa only [Fintype.card_fin] using hedit)
  have hεeq : (k.factorial : ℝ) * ε = η₀ / 2 := by
    dsimp [ε]
    field_simp
  have hG₀ : G₀.TestDense S d η₀ := by
    simpa only [hεeq, add_halves] using hclean
  obtain ⟨i, hi⟩ := hforce n (by omega) G₀ hG₀
  exact hfree i hi

/-- Applying the finite-family closure yields the same positive labelled
copy density from a proved removal theorem for every input graph. -/
theorem exists_supersaturation_of_removal
    (F : ∀ i, KGraph k (Fin (h i))) (hF : ∀ i, (F i).edges.Nonempty)
    (hremoval : ∀ i, Removal (F i)) (S : TestSystem k) {d : ℝ}
    (hd : density F S < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n), G.TestDense S d η →
        ∃ i, δ * (n : ℝ) ^ h i < ((embeddingFunctions (F i) G).card : ℝ) :=
  by
    simpa only [Fintype.card_fin] using
      exists_supersaturation_of_familyRemoval F hF (familyRemoval_of_removal F hremoval) S hd hd1

/-- The same actual count statement on arbitrary finite source types. -/
theorem exists_supersaturation_of_canonical_removal
    {C : ι → Type v} [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (hremoval : ∀ i, Removal ((F i).relabel (Fintype.equivFin (C i))))
    (S : TestSystem k) {d : ℝ} (hd : density F S < d) (hd1 : d ≤ 1) :
    ∃ η : ℝ, 0 < η ∧ ∃ δ : ℝ, 0 < δ ∧ ∃ N : ℕ, 0 < N ∧
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph k (Fin n), G.TestDense S d η →
        ∃ i, δ * (n : ℝ) ^ Fintype.card (C i) <
          ((embeddingFunctions (F i) G).card : ℝ) :=
  exists_supersaturation_of_familyRemoval F hF
    (familyRemoval_of_canonical_removal F hremoval) S hd hd1

end SingletonTransfer.TestDensity
