module

public import SingletonTransfer.Regularity.CardinalUniformColourApproximation
public import SingletonTransfer.Regularity.RankColourApproximation

/-!
# Fibre colour approximation with the source tolerance chosen first

One source tolerance depends only on the old and new colour counts and the
requested new-cell error. Rank, test count, index-cardinality bound and
boundary volume are supplied afterwards. The resulting order cutoff works
for every actual index type and every old fibre label type, and the actual
fibre labels are glued into a total new colour map.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

/-- The source tolerance is independent of all later concentration data.
The same cutoff simultaneously constructs an actual total new label on
all old fibres; empty fibres have exact zero sizes and decoding loss. -/
theorem exists_fiber_colour_approximation_before_index_tests
    (c M : ℕ) (hc : 0 < c) (hM : 0 < M) {γ : ℝ} (hγ : 0 < γ) :
    ∃ δsrc : ℝ, 0 < δsrc ∧ ∀ (k s t : ℕ), 1 ≤ k →
      ∀ ρ : ℝ, 0 < ρ → ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
        ∀ n : ℕ, N ≤ n →
          ∀ (V : I → Type v) [∀ i, Fintype (V i)],
            (∀ i, Fintype.card (V i) ≤ n) →
            ∀ (e : Face k I) (B : Type w) (b : LocalVertices V e.val → B)
              (f : LocalVertices V e.val → Fin c),
              (∀ p, (labelCell b p).Nonempty →
                ρ * (n : ℝ) ^ k ≤ (labelCell b p).card) →
              (∀ p, (labelCell b p).Nonempty → ∀ i,
                RegularOn ((labelCell b p).filter (fun x => f x = i)) (labelCell b p)
                  (FaceTest s e)
                  (relativeDensity ((labelCell b p).filter (fun x => f x = i))
                    (labelCell b p)) δsrc) →
              ∃ (L : LocalVertices V e.val → Fin M) (decode : B → Fin M → Fin c),
                (∀ p j, ((labelCell b p).filter (fun x => L x = j)).card =
                  equitableTarget (labelCell b p).card M j) ∧
                (∀ p, (labelCell b p).Nonempty → ∀ j,
                  RegularOn ((labelCell b p).filter (fun x => L x = j))
                    (labelCell b p) (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
                (∀ p, (labelCell b p).Nonempty → ∀ j,
                  ((labelCell b p).filter (fun x => L x = j)).Nonempty) ∧
                (∀ p, (((labelCell b p).filter
                  (fun x => f x ≠ decode p (L x))).card : ℝ) ≤
                    (2 * c / M : ℝ) * (labelCell b p).card) := by
  obtain ⟨δsrc, hδsrc, hbefore⟩ :=
    exists_source_error_before_index_test_and_boundary.{u, v} c M hc hM hγ
  refine ⟨δsrc, hδsrc, ?_⟩
  intro k s t hk ρ hρ
  obtain ⟨N, hN, hsplit⟩ := hbefore k s t hk ρ hρ
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV hsize e B b f hlarge hsource
  let instCardinalFiberColourIndexDecEq : DecidableEq I := Classical.decEq I
  have hlocal (p : B) :
      ∃ (χ : labelCell b p → Fin M) (decode : Fin M → Fin c),
        (∀ j, (cell (labelCell b p) χ j).card =
          equitableTarget (labelCell b p).card M j) ∧
        ((labelCell b p).Nonempty → ∀ j,
          RegularOn (cell (labelCell b p) χ j) (labelCell b p)
            (FaceTest s e) (M : ℝ)⁻¹ γ) ∧
        ((labelCell b p).Nonempty → ∀ j, (cell (labelCell b p) χ j).Nonempty) ∧
        ((changedLabels (fun x : labelCell b p => f x.val) (decode ∘ χ)).card : ℝ) ≤
          (2 * c / M : ℝ) * (labelCell b p).card := by
    by_cases hp : (labelCell b p).Nonempty
    · obtain ⟨χ, decode, hχsize, hχreg, hχne, hχedit⟩ :=
        hsplit I hI n hn V hsize e (labelCell b p) (hlarge p hp) (fun x => f x.val)
          (fun i => by
            simpa only [cell_restrictLabel_eq_filter] using hsource p hp i)
      exact ⟨χ, decode, hχsize, fun _ => hχreg, fun _ => hχne, hχedit⟩
    · have hΩ : labelCell b p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      let χ : labelCell b p → Fin M :=
        fun x => False.elim (by simpa only [hΩ, Finset.notMem_empty] using x.property)
      let decode : Fin M → Fin c := fun _ => ⟨0, hc⟩
      have hcell (j : Fin M) : cell (labelCell b p) χ j = ∅ :=
        Finset.subset_empty.mp (hΩ ▸ cell_subset (labelCell b p) χ j)
      have hchanged : changedLabels (fun x : labelCell b p => f x.val) (decode ∘ χ) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        intro x _
        simpa only [hΩ, Finset.notMem_empty] using x.property
      refine ⟨χ, decode, ?_, fun hp' => (hp hp').elim, fun hp' => (hp hp').elim, ?_⟩
      · intro j
        simp only [hcell, hΩ, Finset.card_empty, equitableTarget, Nat.zero_div,
          Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
      · simp only [hchanged, hΩ, Finset.card_empty, Nat.cast_zero, mul_zero, le_refl]
  choose χ decode hχsize hχreg hχne hχedit using hlocal
  refine ⟨glueFiberLabels b χ, decode, ?_, ?_, ?_, ?_⟩
  · intro p j
    rw [filter_glueFiberLabels]
    exact hχsize p j
  · intro p hp j
    rw [filter_glueFiberLabels]
    exact hχreg p hp j
  · intro p hp j
    rw [filter_glueFiberLabels]
    exact hχne p hp j
  · intro p
    rw [card_changedLabels_glueFiberLabels]
    exact hχedit p

end SingletonTransfer.Regularity.RandomSplit
