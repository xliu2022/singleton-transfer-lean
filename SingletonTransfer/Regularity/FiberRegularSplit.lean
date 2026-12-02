module

public import SingletonTransfer.Regularity.FiberLabeling
public import SingletonTransfer.Regularity.EquitableFaceSplit

/-!
# One equitable regular label above all actual boundary fibres

Every nonempty old fibre is split separately using the same uniform size
cutoff. The fibrewise colourings are glued into one function on the whole
assignment space. There is no union-bound cost for the number of old fibres.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

open FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

/-- The full source has exactly zero discrepancy, including on empty tests. -/
theorem discrepancyOn_self {X : Type u} [DecidableEq X]
    (Ω : Finset X) (test : Finset X → Prop) : DiscrepancyOn Ω Ω test 1 0 := by
  intro B _ hBΩ
  simp only [discrepancy, Finset.inter_eq_right.mpr hBΩ, one_mul, sub_self,
    abs_zero, zero_mul, le_refl]

/-- Count control relative to one equal share of the whole ambient set
gives reciprocal-density regularity under the square error budget. -/
theorem regularOn_of_full_split_counts {X : Type u} [DecidableEq X]
    {E Ω : Finset X} {test : Finset X → Prop} {q : ℕ} {ε γ : ℝ}
    (hΩ : Ω.Nonempty) (hγ : 0 < γ) (hbudget : ε ≤ γ ^ 2)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((E ∩ B).card : ℝ) - B.card / (q : ℝ)| ≤ ε * Ω.card) :
    RegularOn E Ω test (q : ℝ)⁻¹ γ := by
  have hdisc : DiscrepancyOn E Ω test (q : ℝ)⁻¹ ε := by
    intro B hB hBΩ
    simpa only [discrepancy, div_eq_mul_inv, mul_comm] using hcount B hB hBΩ
  exact (hdisc.mono_error hbudget).regularOn hΩ hγ

/-- A common class-order cutoff yields one total label with exact equitable
sizes and simultaneous test control inside every old actual fibre. The
cutoff is independent of the old label type and the number of its values. -/
theorem exists_equitable_fiber_split_bound (k q s : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (hk : 1 ≤ k) (hq : 0 < q)
    {θ ρ : ℝ} (hθ : 0 < θ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (B : Type w) (b : LocalVertices V e.val → B),
          (∀ p, (labelCell b p).Nonempty →
            ρ * (n : ℝ) ^ k ≤ (labelCell b p).card) →
          ∃ t : LocalVertices V e.val → Fin q,
            (∀ p c, ((labelCell b p).filter (fun x => t x = c)).card =
              equitableTarget (labelCell b p).card q c) ∧
            (∀ p c T, FaceTest s e T → T ⊆ labelCell b p →
              |((((labelCell b p).filter (fun x => t x = c)) ∩ T).card : ℝ) -
                  T.card / (q : ℝ)| ≤
                ((q : ℝ) + 2) * θ * (labelCell b p).card) := by
  let : DecidableEq I := Classical.decEq I
  obtain ⟨N, hN⟩ := exists_equitable_face_split_bound.{u, v} k q s I hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e B b hlarge
  have hlocal (p : B) : ∃ χ : labelCell b p → Fin q,
      (∀ c, (cell (labelCell b p) χ c).card =
        equitableTarget (labelCell b p).card q c) ∧
      (∀ c T, FaceTest s e T → T ⊆ labelCell b p →
        |((cell (labelCell b p) χ c ∩ T).card : ℝ) - T.card / (q : ℝ)| ≤
          ((q : ℝ) + 2) * θ * (labelCell b p).card) := by
    by_cases hp : (labelCell b p).Nonempty
    · obtain ⟨χ, hsize, hcount⟩ :=
        hN n hn V hsize e (labelCell b p) (labelCell b p)
          (Finset.Subset.refl _) (hlarge p hp)
      refine ⟨χ, hsize, ?_⟩
      intro c T hT hTΩ
      simpa only [Finset.inter_eq_right.mpr hTΩ] using hcount c T hT hTΩ
    · have he : labelCell b p = ∅ := Finset.not_nonempty_iff_eq_empty.mp hp
      let χ : labelCell b p → Fin q := fun x => False.elim (by simpa [he] using x.property)
      have hc (c : Fin q) : cell (labelCell b p) χ c = ∅ :=
        Finset.subset_empty.mp (he ▸ cell_subset (labelCell b p) χ c)
      refine ⟨χ, ?_, ?_⟩
      · intro c
        simp only [hc, he, Finset.card_empty, equitableTarget, Nat.zero_div,
          Nat.zero_mod, Nat.not_lt_zero, ↓reduceIte, Nat.add_zero]
      · intro c T _ hTΩ
        have hT : T = ∅ := Finset.subset_empty.mp (he ▸ hTΩ)
        simp only [hc, he, hT, Finset.empty_inter, Finset.card_empty, Nat.cast_zero,
          zero_div, sub_self, abs_zero, mul_zero, le_refl]
  choose χ hχsize hχcount using hlocal
  refine ⟨glueFiberLabels b χ, ?_, ?_⟩
  · intro p c
    rw [filter_glueFiberLabels]
    exact hχsize p c
  · intro p c T hT hTΩ
    rw [filter_glueFiberLabels]
    exact hχcount p c T hT hTΩ

/-- Prescribing the final error chooses the concentration tolerance
internally. All old fibres are simultaneously divided into regular cells
at the reciprocal target density, retaining their exact finite sizes. -/
theorem exists_equitable_regular_fiber_split_bound (k q s : ℕ) (I : Type u)
    [Fintype I] [LinearOrder I] (hk : 1 ≤ k) (hq : 0 < q)
    {γ ρ : ℝ} (hγ : 0 < γ) (hρ : 0 < ρ) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ (V : I → Type v) [∀ i, Fintype (V i)],
        (∀ i, Fintype.card (V i) ≤ n) →
        ∀ (e : Face k I) (B : Type w) (b : LocalVertices V e.val → B),
          (∀ p, (labelCell b p).Nonempty →
            ρ * (n : ℝ) ^ k ≤ (labelCell b p).card) →
          ∃ t : LocalVertices V e.val → Fin q,
            (∀ p c, ((labelCell b p).filter (fun x => t x = c)).card =
              equitableTarget (labelCell b p).card q c) ∧
            (∀ p, (labelCell b p).Nonempty → ∀ c,
              RegularOn ((labelCell b p).filter (fun x => t x = c))
                (labelCell b p) (FaceTest s e) (q : ℝ)⁻¹ γ) := by
  let : DecidableEq I := Classical.decEq I
  let θ : ℝ := γ ^ 2 / ((q : ℝ) + 2)
  have hq2 : (0 : ℝ) < (q : ℝ) + 2 := by positivity
  have hθ : 0 < θ := div_pos (sq_pos_of_pos hγ) hq2
  have hbudget : ((q : ℝ) + 2) * θ ≤ γ ^ 2 := by
    dsimp [θ]
    rw [mul_div_cancel₀ _ hq2.ne']
  obtain ⟨N, hN⟩ := exists_equitable_fiber_split_bound.{u, v, w} k q s I hk hq hθ hρ
  refine ⟨N, ?_⟩
  intro n hn V instV hsize e B b hlarge
  obtain ⟨t, hsize, hcount⟩ := hN n hn V hsize e B b hlarge
  refine ⟨t, hsize, ?_⟩
  intro p hp c
  exact regularOn_of_full_split_counts hp hγ hbudget (hcount p c)

end SingletonTransfer.Regularity.RandomSplit
