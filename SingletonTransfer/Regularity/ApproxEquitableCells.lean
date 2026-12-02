module

public import SingletonTransfer.Regularity.RefinedBoundaryRegularity

/-!
# Approximate cell sizes on actual lower boundaries

The appropriate approximate equitability condition compares each actual
cell with its reciprocal share of its own lower boundary. It imposes no
integer rounding rule. Regular cell densities imply this condition by
testing the whole boundary; empty boundaries contribute zero on both sides.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a : ℕ → ℕ}

/-- Each cell is close to its reciprocal share of its actual lower boundary. -/
def ApproxEquitableCells (P : Labeling V s a) (ε : ℕ → ℝ) : Prop :=
  ∀ p : Profile I s a, ∀ X : ↥(completeFaces (I := I) s), 2 ≤ X.val.card →
    |((relation P p X.val).card : ℝ) -
        (lowerDomain (relation P p) X.val).card / (a X.val.card : ℝ)| ≤
      ε X.val.card * (lowerDomain (relation P p) X.val).card

theorem ApproxEquitableCells.mono_error {P : Labeling V s a} {ε ε' : ℕ → ℝ}
    (h : ApproxEquitableCells P ε)
    (hle : ∀ j ∈ Finset.Icc 2 s, ε j ≤ ε' j) : ApproxEquitableCells P ε' := by
  intro p X hX
  have hj : X.val.card ∈ Finset.Icc 2 s :=
    Finset.mem_Icc.mpr ⟨hX, ((mem_completeFaces s X.val).mp X.property).2⟩
  exact (h p X hX).trans (mul_le_mul_of_nonneg_right (hle X.val.card hj)
    (Nat.cast_nonneg _))

/-- The count formulation gives the expected additive density interval. -/
theorem ApproxEquitableCells.card_bounds {P : Labeling V s a} {ε : ℕ → ℝ}
    (h : ApproxEquitableCells P ε) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card) :
    ((a X.val.card : ℝ)⁻¹ - ε X.val.card) *
        (lowerDomain (relation P p) X.val).card ≤ (relation P p X.val).card ∧
      ((relation P p X.val).card : ℝ) ≤ ((a X.val.card : ℝ)⁻¹ + ε X.val.card) *
        (lowerDomain (relation P p) X.val).card := by
  have hb := abs_le.mp (h p X hX)
  simp only [div_eq_mul_inv] at hb
  constructor <;> nlinarith only [hb.1, hb.2]

/-- On a nonempty boundary, the actual relative density is close to its target. -/
theorem ApproxEquitableCells.relativeDensity_le {P : Labeling V s a} {ε : ℕ → ℝ}
    (h : ApproxEquitableCells P ε) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card)
    (hΩ : (lowerDomain (relation P p) X.val).Nonempty) :
    |relativeDensity (relation P p X.val) (lowerDomain (relation P p) X.val) -
      (a X.val.card : ℝ)⁻¹| ≤ ε X.val.card := by
  have hcard : (0 : ℝ) < (lowerDomain (relation P p) X.val).card :=
    Nat.cast_pos.mpr hΩ.card_pos
  apply (mul_le_mul_iff_left₀ hcard).mp
  rw [← abs_discrepancy_eq]
  simpa only [discrepancy, Finset.inter_eq_left.mpr (relation_coherent P p X.val),
    div_eq_mul_inv, mul_comm] using h p X hX

/-- A positive lower density guarantees an actual nonempty cell. -/
theorem ApproxEquitableCells.relation_nonempty {P : Labeling V s a} {ε : ℕ → ℝ}
    (h : ApproxEquitableCells P ε) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card)
    (hΩ : (lowerDomain (relation P p) X.val).Nonempty)
    (hε : ε X.val.card < (a X.val.card : ℝ)⁻¹) :
    (relation P p X.val).Nonempty := by
  have hpos : (0 : ℝ) < (relation P p X.val).card :=
    (mul_pos (sub_pos.mpr hε) (Nat.cast_pos.mpr hΩ.card_pos)).trans_le
      (h.card_bounds p X hX).1
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

/-- Approximate positive cell densities give exactly the prescribed number
of distinct nonempty colours above this actual boundary. -/
theorem ApproxEquitableCells.boundary_cells_full {P : Labeling V s a} {ε : ℕ → ℝ}
    (h : ApproxEquitableCells P ε) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card)
    (hΩ : (lowerDomain (relation P p) X.val).Nonempty)
    (hε : ε X.val.card < (a X.val.card : ℝ)⁻¹) :
    (∀ c : Fin (a X.val.card),
      (relation P (Function.update p X c) X.val).Nonempty) ∧
      (Finset.univ.image (fun c : Fin (a X.val.card) =>
        relation P (Function.update p X c) X.val)).card = a X.val.card := by
  classical
  have hnonempty (c : Fin (a X.val.card)) :
      (relation P (Function.update p X c) X.val).Nonempty :=
    h.relation_nonempty (Function.update p X c) X hX
      (by simpa only [lowerDomain_update] using hΩ) hε
  refine ⟨hnonempty, ?_⟩
  rw [Finset.card_image_of_injective _ (relation_update_injective P p X hnonempty),
    Finset.card_univ, Fintype.card_fin]

variable [LinearOrder I]

/-- Testing the whole actual boundary proves approximate equitability from
regularity, without requiring an upper bound on the regularity error. -/
theorem RegularCells.approxEquitableCells {P : Labeling V s a}
    {q : Finset I → ℕ} {δ : ℕ → ℝ} (h : RegularCells P q δ)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) : ApproxEquitableCells P δ := by
  classical
  let : DecidableEq I := fun x y => Classical.propDecidable (x = y)
  intro p X hX
  have hXs := ((mem_completeFaces s X.val).mp X.property).2
  have hj : X.val.card ∈ Finset.Icc 2 s := Finset.mem_Icc.mpr ⟨hX, hXs⟩
  by_cases hΩ : (lowerDomain (relation P p) X.val).Nonempty
  · have hr := (regularOn_lowerDomain_iff_cliqueUnion (relation P p)
      (relation_coherent P p) hX (⟨X.val, rfl⟩ : Face X.val.card I)
      (relation P p X.val) ((a X.val.card : ℝ)⁻¹) (δ X.val.card)).mpr
        (h p X.val hX hXs hΩ)
    have hd := hr.discrepancyOn (reciprocal_mem_unit_interval (ha X.val.card hj))
      (hδ X.val.card hj)
    have hb := hd (lowerDomain (relation P p) X.val)
      (lowerDomain_isFaceTest P p _ hX (hq X.val hX hXs)) (Finset.Subset.refl _)
    simpa only [discrepancy, Finset.inter_eq_left.mpr (relation_coherent P p X.val),
      div_eq_mul_inv, mul_comm] using hb
  · have hboundary := Finset.not_nonempty_iff_eq_empty.mp hΩ
    have hcell : relation P p X.val = ∅ :=
      Finset.subset_empty.mp (hboundary ▸ relation_coherent P p X.val)
    simp [hboundary, hcell]

end SingletonTransfer.Regularity.ComplexPartition
