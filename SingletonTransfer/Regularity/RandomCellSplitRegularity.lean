module

public import SingletonTransfer.Regularity.RandomCellSplitSets
public import SingletonTransfer.Regularity.Relative

/-!
# Regularity inherited by random colour cells

Uniform control of every permitted actual test transfers discrepancy from
the source to each colour cell. Combining the proved random splitting
with the regularity/discrepancy conversion gives simultaneous regularity
of all the cells at the divided density.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.RandomSplit

universe u

variable {X : Type u} [DecidableEq X] {q : ℕ}

/-- A cell's discrepancy is its random count error plus one `q`th of the
source discrepancy. -/
theorem abs_discrepancy_cell_le (E B : Finset X) (χ : E → Fin q) (c : Fin q)
    (d : ℝ) {η : ℝ} (hq : 0 < q)
    (hcount : |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤ η) :
    |discrepancy (cell E χ c) B (d / q)| ≤ η + |discrepancy E B d| / q := by
  have hq0 : (0 : ℝ) ≤ q := by exact_mod_cast hq.le
  have he : discrepancy (cell E χ c) B (d / q) =
      (((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)) +
        discrepancy E B d / q := by
    unfold discrepancy
    ring
  rw [he]
  calc
    _ ≤ |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| +
        |discrepancy E B d / q| := abs_add_le _ _
    _ ≤ η + |discrepancy E B d| / q := by
      rw [abs_div, abs_of_nonneg hq0]
      exact add_le_add hcount le_rfl

/-- Uniform count approximation preserves discrepancy on every allowed test. -/
theorem discrepancyOn_cell {E Ω : Finset X} {test : Finset X → Prop}
    {d θ ε : ℝ} (χ : E → Fin q) (c : Fin q) (hq : 0 < q)
    (hE : DiscrepancyOn E Ω test d θ)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤ ε * Ω.card) :
    DiscrepancyOn (cell E χ c) Ω test (d / q) (ε + θ / q) := by
  intro B hB hBΩ
  calc
    |discrepancy (cell E χ c) B (d / q)| ≤
        ε * Ω.card + |discrepancy E B d| / q :=
      abs_discrepancy_cell_le E B χ c d hq (hcount B hB hBΩ)
    _ ≤ ε * Ω.card + (θ * Ω.card) / q :=
      add_le_add le_rfl (div_le_div_of_nonneg_right (hE B hB hBΩ) (Nat.cast_nonneg _))
    _ = (ε + θ / q) * Ω.card := by ring

/-- A quantitative regularity consequence, retaining the original test
predicate and using only a single new error parameter `γ`. -/
theorem regularOn_cell {E Ω : Finset X} {test : Finset X → Prop}
    {d δ ε γ : ℝ} (χ : E → Fin q) (c : Fin q) (hq : 0 < q)
    (hE : RegularOn E Ω test d δ) (hd : d ∈ Set.Icc 0 1) (hδ : 0 ≤ δ)
    (hΩ : Ω.Nonempty) (hγ : 0 < γ) (hbudget : ε + δ / q ≤ γ ^ 2)
    (hcount : ∀ B, test B → B ⊆ Ω →
      |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| ≤ ε * Ω.card) :
    RegularOn (cell E χ c) Ω test (d / q) γ := by
  have hdisc := discrepancyOn_cell χ c hq (hE.discrepancyOn hd hδ) hcount
  have hdisc' : DiscrepancyOn (cell E χ c) Ω test (d / q) (γ ^ 2) := by
    intro B hB hBΩ
    exact (hdisc B hB hBΩ).trans
      (mul_le_mul_of_nonneg_right hbudget (Nat.cast_nonneg _))
  exact hdisc'.regularOn hΩ hγ

/-- A finite covering family of permitted tests admits simultaneous regular
colour cells with controlled sizes and controlled actual test counts. -/
theorem exists_split_regularOn {E Ω : Finset X} {test : Finset X → Prop}
    (T : Finset (Finset X)) (hEne : E.Nonempty) (hq : 0 < q)
    {d δ ε γ : ℝ} (hE : RegularOn E Ω test d δ)
    (hd : d ∈ Set.Icc 0 1) (hδ : 0 ≤ δ) (hε : 0 ≤ ε)
    (hΩ : Ω.Nonempty) (hγ : 0 < γ) (hbudget : ε + δ / q ≤ γ ^ 2)
    (hcover : ∀ B, test B → B ⊆ Ω → B ∈ T)
    (hfailure : 2 * (q : ℝ) * (T.card + 1) *
      Real.exp (-2 * (ε * Ω.card) ^ 2 / E.card) < 1) :
    ∃ χ : E → Fin q,
      (∀ c, |((cell E χ c).card : ℝ) - E.card / (q : ℝ)| < ε * Ω.card) ∧
      (∀ c B, B ∈ T →
        |((cell E χ c ∩ B).card : ℝ) - (E ∩ B).card / (q : ℝ)| < ε * Ω.card) ∧
      (∀ c, RegularOn (cell E χ c) Ω test (d / q) γ) := by
  obtain ⟨χ, hsize, htests⟩ := exists_split_test_counts_and_sizes E hEne hq
    (fun B : T => B.val) (mul_nonneg hε (Nat.cast_nonneg Ω.card))
    (by simpa only [Fintype.card_coe] using hfailure)
  refine ⟨χ, hsize, ?_, ?_⟩
  · intro c B hB
    exact htests c ⟨B, hB⟩
  · intro c
    apply regularOn_cell χ c hq hE hd hδ hΩ hγ hbudget
    intro B hB hBΩ
    exact (htests c ⟨B, hcover B hB hBΩ⟩).le

end SingletonTransfer.Regularity.RandomSplit
