module

public import SingletonTransfer.Regularity.CardinalUniformColourApproximation
public import SingletonTransfer.Regularity.RankColourApproximation

/-!
# Actual total colour maps on full crossing faces

The local concentration theorem is transported from the subtype of the
whole assignment set to a total colour map. The cutoff is uniform over
every index type with the specified numerical cardinality bound, and the
decoder error counts actual assignments in the original domain.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

/-- Extending a label on the whole finite domain changes none of its cells. -/
theorem cell_univ_eq_labelCell {X : Type u} [Fintype X] {M : ℕ}
    (χ : ↥(Finset.univ : Finset X) → Fin M) (j : Fin M) :
    cell Finset.univ χ j = labelCell (fun x => χ ⟨x, Finset.mem_univ x⟩) j := by
  ext x
  simp only [mem_cell, mem_labelCell]
  constructor
  · rintro ⟨hx, hχ⟩
    exact hχ
  · intro hχ
    exact ⟨Finset.mem_univ x, hχ⟩

/-- The whole-domain subtype and total-domain descriptions count exactly
the same changed assignments. -/
theorem card_changedLabels_univ {X : Type u} {C : Type w} [Fintype X]
    (f : X → C) (g : ↥(Finset.univ : Finset X) → C) :
    (changedLabels (fun x : ↥(Finset.univ : Finset X) => f x.val) g).card =
      (changedLabels f (fun x => g ⟨x, Finset.mem_univ x⟩)).card := by
  have hmap : (changedLabels (fun x : ↥(Finset.univ : Finset X) => f x.val) g).map
      ⟨Subtype.val, Subtype.val_injective⟩ =
        changedLabels f (fun x => g ⟨x, Finset.mem_univ x⟩) := by
    ext x
    simp only [Finset.mem_map, mem_changedLabels, Function.Embedding.coeFn_mk]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hx
      exact ⟨⟨x, Finset.mem_univ x⟩, hx, rfl⟩
  rw [← hmap, Finset.card_map]

/-- One source tolerance works before the rank, tests, and index-count
bound are fixed. On a full crossing face it yields an actual total label
map with exact equitable sizes, regular cells, and its own decoder. -/
theorem exists_total_colour_approximation_before_index_tests
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (k q t : ℕ), 1 ≤ k →
      ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) = n) →
            ∀ (e : Face k I) (f : LocalVertices V e.val → Fin c),
              (∀ i, RegularOn (labelCell f i) Finset.univ (FaceTest q e)
                (relativeDensity (labelCell f i) Finset.univ) δ) →
              ∃ (L : LocalVertices V e.val → Fin M) (decode : Fin M → Fin c),
                (∀ j, (labelCell L j).card = equitableTarget (n ^ k) M j) ∧
                (∀ j, RegularOn (labelCell L j) Finset.univ
                  (FaceTest q e) (M : ℝ)⁻¹ γ) ∧
                (∀ j, (labelCell L j).Nonempty) ∧
                ((changedLabels f (decode ∘ L)).card : ℝ) ≤
                  (2 * c / M : ℝ) * (n : ℝ) ^ k := by
  obtain ⟨δ, hδ, hsplit⟩ :=
    exists_source_error_before_index_test_and_boundary.{u, v} c M hc hM hγ
  refine ⟨δ, hδ, ?_⟩
  intro k q t hk
  obtain ⟨N, hN, hNspec⟩ := hsplit k q t hk 1 zero_lt_one
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV hsize e f hsource
  let Ω : Finset (LocalVertices V e.val) := Finset.univ
  have hcard : Ω.card = n ^ k := by
    rw [Finset.card_univ, LocalVertices.card_eq_pow hsize, e.property]
  have hlarge : (1 : ℝ) * (n : ℝ) ^ k ≤ Ω.card := by
    rw [hcard, Nat.cast_pow, one_mul]
  have hsource' (i : Fin c) :
      RegularOn (cell Ω (fun x => f x.val) i) Ω (FaceTest q e)
        (relativeDensity (cell Ω (fun x => f x.val) i) Ω) δ := by
    have hcell : cell Ω (fun x => f x.val) i = labelCell f i := by
      rw [cell_restrictLabel_eq_filter]
      ext x
      simp only [Ω, Finset.mem_filter, Finset.mem_univ, true_and, mem_labelCell]
    simpa only [hcell, Ω] using hsource i
  obtain ⟨χ, decode, hχsize, hχreg, hχne, hχedit⟩ :=
    hNspec I hI n hn V (fun i => (hsize i).le) e Ω hlarge
      (fun x => f x.val) hsource'
  let L : LocalVertices V e.val → Fin M := fun x => χ ⟨x, Finset.mem_univ x⟩
  have hcell (j : Fin M) : cell Ω χ j = labelCell L j :=
    cell_univ_eq_labelCell χ j
  refine ⟨L, decode, ?_, ?_, ?_, ?_⟩
  · intro j
    simpa only [hcell, hcard] using hχsize j
  · intro j
    simpa only [hcell, Ω] using hχreg j
  · intro j
    simpa only [hcell] using hχne j
  · rw [card_changedLabels_univ, hcard, Nat.cast_pow] at hχedit
    exact hχedit

end SingletonTransfer.Regularity.RandomSplit
