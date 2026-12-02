module

public import SingletonTransfer.Regularity.FacePartition
public import Mathlib.Tactic.Linarith

/-!
# Density extraction from actual polyad counts

The ambient set `Ω` can be a crossing clique test in a fixed lower complex.
Its pieces are the actual profile fibers, and `H` is the set of host edges
inside it.  We retain these unequal sizes throughout the argument.

The extraction inequality bounds the edge count by the capacity of dense
regular cells, the low-density contribution, and the entire irregular mass.
Balanced cell counts then yield an unweighted reduced constituent.  The
regularity predicate is an input to this finite selection argument; no
existence of a regular partition or embedding theorem is asserted here.
-/

@[expose] public section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

open scoped BigOperators

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  (P : FacePartition k I V)

/-- The total number of ambient cliques lying in irregular polyads. -/
noncomputable def irregularMass (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (regular : P.Profile e → Prop) : ℝ :=
  ∑ p : P.Profile e, if regular p then 0 else ((P.cellEdges e Ω p).card : ℝ)

/-- A reduced edge represents a regular polyad with relative density above `τ`. -/
noncomputable def denseProfiles (e : Face k I)
    (Ω H : Finset (LocalVertices V e.val)) (regular : P.Profile e → Prop)
    (τ : ℝ) : Finset (P.Profile e) :=
  Finset.univ.filter fun p => regular p ∧
    τ * ((P.cellEdges e Ω p).card : ℝ) < ((P.cellEdges e H p).card : ℝ)

@[simp] theorem mem_denseProfiles (e : Face k I)
    (Ω H : Finset (LocalVertices V e.val)) (regular : P.Profile e → Prop)
    (τ : ℝ) (p : P.Profile e) :
    p ∈ P.denseProfiles e Ω H regular τ ↔ regular p ∧
      τ * ((P.cellEdges e Ω p).card : ℝ) < ((P.cellEdges e H p).card : ℝ) := by
  simp only [denseProfiles, Finset.mem_filter, Finset.mem_univ, true_and]

theorem irregularMass_nonneg (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (regular : P.Profile e → Prop) :
    0 ≤ P.irregularMass e Ω regular := by
  apply Finset.sum_nonneg
  intro p _
  split_ifs <;> positivity

/-- The irregular mass counts actual bad cliques once, rather than counting
labels or overcounting overlaps. -/
theorem irregularMass_eq_card (e : Face k I)
    (Ω : Finset (LocalVertices V e.val)) (regular : P.Profile e → Prop) :
    P.irregularMass e Ω regular =
      ((Ω.filter fun a => ¬ regular (P.profile e a)).card : ℝ) := by
  have hnat : (∑ p ∈ Finset.univ.filter (fun p : P.Profile e => ¬ regular p),
      (P.cellEdges e Ω p).card) =
        (Ω.filter fun a => ¬ regular (P.profile e a)).card := by
    simpa only [cellEdges, Finset.mem_filter, Finset.mem_univ, true_and] using
      Finset.sum_card_fiberwise_eq_card_filter Ω
        (Finset.univ.filter fun p : P.Profile e => ¬ regular p) (P.profile e)
  have hreal : (∑ p ∈ Finset.univ.filter (fun p : P.Profile e => ¬ regular p),
      ((P.cellEdges e Ω p).card : ℝ)) =
        ((Ω.filter fun a => ¬ regular (P.profile e a)).card : ℝ) := by
    exact_mod_cast hnat
  simpa only [irregularMass, Finset.sum_filter, ite_not] using hreal

/-- The exact edge aggregation followed by the three possible contributions.
The only cell-size bound is the explicit upper bound `B`. -/
theorem edge_card_le_denseProfiles (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω)
    (regular : P.Profile e → Prop) {τ B : ℝ} (hτ : 0 ≤ τ)
    (hB : ∀ p : P.Profile e, ((P.cellEdges e Ω p).card : ℝ) ≤ B) :
    (H.card : ℝ) ≤ B * ((P.denseProfiles e Ω H regular τ).card : ℝ) +
      τ * (Ω.card : ℝ) + P.irregularMass e Ω regular := by
  have hpoint (p : P.Profile e) :
      ((P.cellEdges e H p).card : ℝ) ≤
        (if p ∈ P.denseProfiles e Ω H regular τ then B else 0) +
        τ * ((P.cellEdges e Ω p).card : ℝ) +
        (if regular p then 0 else ((P.cellEdges e Ω p).card : ℝ)) := by
    have he : ((P.cellEdges e H p).card : ℝ) ≤ ((P.cellEdges e Ω p).card : ℝ) := by
      exact_mod_cast P.card_cellEdges_mono e hH p
    have hlow : 0 ≤ τ * ((P.cellEdges e Ω p).card : ℝ) := mul_nonneg hτ (by positivity)
    by_cases hr : regular p
    · by_cases hd : p ∈ P.denseProfiles e Ω H regular τ
      · simp only [hd, hr, ite_true, add_zero]
        exact le_add_of_le_of_nonneg (he.trans (hB p)) hlow
      · have hsmall : ((P.cellEdges e H p).card : ℝ) ≤
            τ * ((P.cellEdges e Ω p).card : ℝ) := by
          by_contra h
          exact hd ((P.mem_denseProfiles e Ω H regular τ p).mpr ⟨hr, lt_of_not_ge h⟩)
        simpa only [hd, hr, ite_false, ite_true, zero_add, add_zero] using hsmall
    · have hd : p ∉ P.denseProfiles e Ω H regular τ :=
        fun hp => hr ((P.mem_denseProfiles e Ω H regular τ p).mp hp).1
      simp only [hd, hr, ite_false, zero_add]
      exact le_add_of_nonneg_of_le hlow he
  have hsum := Finset.sum_le_sum fun p (_ : p ∈ (Finset.univ : Finset (P.Profile e))) =>
    hpoint p
  have hgood : (∑ p : P.Profile e,
      if p ∈ P.denseProfiles e Ω H regular τ then B else 0) =
        B * ((P.denseProfiles e Ω H regular τ).card : ℝ) := by
    rw [← Finset.sum_filter]
    simp [denseProfiles, mul_comm]
  simpa only [Finset.sum_add_distrib, hgood, ← Finset.mul_sum,
    P.sum_cast_card_cellEdges, irregularMass] using hsum

/-- Absorb the test error, low-density cells, and irregular mass before dividing
by the common upper capacity. -/
theorem denseProfiles_card_lower (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω)
    (regular : P.Profile e → Prop) {τ B d err : ℝ} (hτ : 0 ≤ τ)
    (hB : ∀ p : P.Profile e, ((P.cellEdges e Ω p).card : ℝ) ≤ B)
    (hdense : d * (Ω.card : ℝ) - err ≤ (H.card : ℝ)) :
    (d - τ) * (Ω.card : ℝ) - err - P.irregularMass e Ω regular ≤
      B * ((P.denseProfiles e Ω H regular τ).card : ℝ) := by
  have h := P.edge_card_le_denseProfiles e hH regular hτ hB
  linarith

/-- A quantitative balanced-cell form.  `B` is a nominal cell size, `ξ` controls
the lower bound on the whole test, and `η` controls the largest individual cell.
The error and irregular mass are measured on the same nominal scale. -/
theorem denseProfiles_card_of_balanced (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω)
    (regular : P.Profile e → Prop) {τ B d err ξ η β γ : ℝ}
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (hBpos : 0 < B) (hη : 0 < 1 + η)
    (hupper : ∀ p : P.Profile e,
      ((P.cellEdges e Ω p).card : ℝ) ≤ (1 + η) * B)
    (hlower : (1 - ξ) * B * (Fintype.card (P.Profile e) : ℝ) ≤ (Ω.card : ℝ))
    (hdense : d * (Ω.card : ℝ) - err ≤ (H.card : ℝ))
    (herr : err ≤ γ * B * (Fintype.card (P.Profile e) : ℝ))
    (hirreg : P.irregularMass e Ω regular ≤
      β * B * (Fintype.card (P.Profile e) : ℝ)) :
    (((d - τ) * (1 - ξ) - γ - β) / (1 + η)) *
        (Fintype.card (P.Profile e) : ℝ) ≤
      ((P.denseProfiles e Ω H regular τ).card : ℝ) := by
  have hbase := P.denseProfiles_card_lower e hH regular hτ hupper hdense
  have hscaled := mul_le_mul_of_nonneg_left hlower (sub_nonneg.mpr hdτ)
  have hnum : ((d - τ) * (1 - ξ) - γ - β) *
      (Fintype.card (P.Profile e) : ℝ) ≤
        (1 + η) * ((P.denseProfiles e Ω H regular τ).card : ℝ) := by
    apply (mul_le_mul_iff_left₀ hBpos).mp
    nlinarith [hbase, hscaled, herr, hirreg]
  rw [div_mul_eq_mul_div, div_le_iff₀ hη]
  simpa only [mul_comm (1 + η)] using hnum

/-- The actual reduced hypergraph selected from the profile fibers. -/
noncomputable def toReduced
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (regular : ∀ e : Face k I, P.Profile e → Prop) (τ : ℝ) : ReducedGraph k I where
  size := P.size
  size_pos := P.size_pos
  tuples := fun e => P.denseProfiles e (Ω e) (H e) (regular e) τ

/-- Per-constituent lower bounds are exactly reduced uniform density. -/
theorem toReduced_uniformDense
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (regular : ∀ e : Face k I, P.Profile e → Prop) (τ D : ℝ)
    (hcount : ∀ e : Face k I,
      D * (Fintype.card (P.Profile e) : ℝ) ≤
        ((P.denseProfiles e (Ω e) (H e) (regular e) τ).card : ℝ)) :
    (P.toReduced Ω H regular τ).UniformDense D := by
  intro e
  have hc := hcount e
  rw [P.profile_card, Nat.cast_prod] at hc
  exact hc

/-- Uniform clique-test lower bounds and balanced actual polyad sizes produce
the specified dense reduced hypergraph, with every loss displayed explicitly. -/
theorem toReduced_uniformDense_of_balanced
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (regular : ∀ e : Face k I, P.Profile e → Prop)
    (B err : Face k I → ℝ) {τ d ξ η β γ : ℝ}
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (hη : 0 < 1 + η)
    (hH : ∀ e, H e ⊆ Ω e) (hB : ∀ e, 0 < B e)
    (hupper : ∀ e (p : P.Profile e),
      ((P.cellEdges e (Ω e) p).card : ℝ) ≤ (1 + η) * B e)
    (hlower : ∀ e, (1 - ξ) * B e * (Fintype.card (P.Profile e) : ℝ) ≤
      ((Ω e).card : ℝ))
    (hdense : ∀ e, d * ((Ω e).card : ℝ) - err e ≤ ((H e).card : ℝ))
    (herr : ∀ e, err e ≤ γ * B e * (Fintype.card (P.Profile e) : ℝ))
    (hirreg : ∀ e, P.irregularMass e (Ω e) (regular e) ≤
      β * B e * (Fintype.card (P.Profile e) : ℝ)) :
    (P.toReduced Ω H regular τ).UniformDense
      (((d - τ) * (1 - ξ) - γ - β) / (1 + η)) := by
  apply P.toReduced_uniformDense
  intro e
  exact P.denseProfiles_card_of_balanced e (hH e) (regular e)
    hτ hdτ (hB e) hη (hupper e) (hlower e) (hdense e) (herr e) (hirreg e)

end SingletonTransfer.Regularity.FacePartition
