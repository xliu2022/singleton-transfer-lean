module

public import SingletonTransfer.Regularity.PolyadDensity
public import SingletonTransfer.Regularity.Relative

/-!
# Selecting polyads with actual relative regularity

The counting selection is instantiated with `RegularOn`, evaluated at each
polyad's actual relative density.  A selected profile has a nonempty actual
clique cell and satisfies the asserted relative-density threshold.  Thus the
selected labels retain both properties required of reduced edges.
-/

@[expose] public section

namespace SingletonTransfer.Regularity.FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {k : ℕ} {I : Type u} [LinearOrder I] {V : I → Type v}
  (P : FacePartition k I V)

theorem cellEdges_eq_inter_of_subset (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω) (p : P.Profile e) :
    P.cellEdges e H p = H ∩ P.cellEdges e Ω p := by
  ext a
  simp only [cellEdges, Finset.mem_filter, Finset.mem_inter]
  exact ⟨fun h => ⟨h.1, hH h.1, h.2⟩, fun h => ⟨h.1, h.2.2⟩⟩

theorem relativeDensity_cellEdges (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω) (p : P.Profile e) :
    relativeDensity H (P.cellEdges e Ω p) =
      ((P.cellEdges e H p).card : ℝ) / ((P.cellEdges e Ω p).card : ℝ) := by
  rw [relativeDensity, ← P.cellEdges_eq_inter_of_subset e hH p]

/-- Empty polyads never define a dense reduced edge. -/
theorem cellEdges_nonempty_of_mem_denseProfiles (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω)
    (regular : P.Profile e → Prop) {τ : ℝ} {p : P.Profile e}
    (hp : p ∈ P.denseProfiles e Ω H regular τ) : (P.cellEdges e Ω p).Nonempty := by
  apply Finset.card_pos.mp
  have he := P.card_cellEdges_mono e hH p
  have hd := ((P.mem_denseProfiles e Ω H regular τ p).mp hp).2
  by_contra hpos
  have hz : (P.cellEdges e Ω p).card = 0 := Nat.eq_zero_of_not_pos hpos
  have hez : (P.cellEdges e H p).card = 0 := Nat.eq_zero_of_le_zero (hz ▸ he)
  simp only [hz, hez, Nat.cast_zero, mul_zero, lt_self_iff_false] at hd

/-- The multiplicative selection criterion is precisely a strict relative
density threshold; the nonnegative threshold excludes the empty case. -/
theorem mem_denseProfiles_iff_relativeDensity (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)} (hH : H ⊆ Ω)
    (regular : P.Profile e → Prop) {τ : ℝ} (hτ : 0 ≤ τ) (p : P.Profile e) :
    p ∈ P.denseProfiles e Ω H regular τ ↔
      regular p ∧ τ < relativeDensity H (P.cellEdges e Ω p) := by
  rw [P.mem_denseProfiles, P.relativeDensity_cellEdges e hH p]
  by_cases hp : 0 < (P.cellEdges e Ω p).card
  · rw [lt_div_iff₀ (Nat.cast_pos.mpr hp)]
  · have hz : (P.cellEdges e Ω p).card = 0 := Nat.eq_zero_of_not_pos hp
    have hez : (P.cellEdges e H p).card = 0 := Nat.eq_zero_of_le_zero
      (hz ▸ P.card_cellEdges_mono e hH p)
    simp only [hz, hez, Nat.cast_zero, mul_zero, lt_self_iff_false, and_false,
      div_zero, not_lt.mpr hτ]

/-- Relative regularity of a particular actual polyad, around its actual
relative density and against the specified finite tests. -/
def PolyadRegular (e : Face k I) (Ω H : Finset (LocalVertices V e.val))
    (test : P.Profile e → Finset (LocalVertices V e.val) → Prop) (δ : ℝ)
    (p : P.Profile e) : Prop :=
  RegularOn H (P.cellEdges e Ω p) (test p)
    (relativeDensity H (P.cellEdges e Ω p)) δ

/-- The same actual regularity supplies absolute discrepancy on all tests. -/
theorem PolyadRegular.discrepancyOn (e : Face k I)
    {Ω H : Finset (LocalVertices V e.val)}
    {test : P.Profile e → Finset (LocalVertices V e.val) → Prop}
    {δ : ℝ} {p : P.Profile e}
    (h : P.PolyadRegular e Ω H test δ p) (hδ : 0 ≤ δ) :
    DiscrepancyOn H (P.cellEdges e Ω p) (test p)
      (relativeDensity H (P.cellEdges e Ω p)) δ :=
  RegularOn.discrepancyOn h
    ⟨relativeDensity_nonneg _ _, relativeDensity_le_one _ _⟩ hδ

/-- The reduced graph selected using actual relative regularity. -/
noncomputable def regularReduced
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (test : ∀ e : Face k I, P.Profile e → Finset (LocalVertices V e.val) → Prop)
    (δ τ : ℝ) : ReducedGraph k I :=
  P.toReduced Ω H (fun e => P.PolyadRegular e (Ω e) (H e) (test e) δ) τ

/-- Every selected reduced edge certifies regularity, positive actual support,
and the required relative-density threshold. -/
theorem regularReduced_edge (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (test : ∀ e : Face k I, P.Profile e → Finset (LocalVertices V e.val) → Prop)
    {δ τ : ℝ} (hτ : 0 ≤ τ) (hH : ∀ e, H e ⊆ Ω e)
    (e : Face k I) (p : P.Profile e)
    (hp : p ∈ (P.regularReduced Ω H test δ τ).tuples e) :
    RegularOn (H e) (P.cellEdges e (Ω e) p) (test e p)
        (relativeDensity (H e) (P.cellEdges e (Ω e) p)) δ ∧
      (P.cellEdges e (Ω e) p).Nonempty ∧
        τ < relativeDensity (H e) (P.cellEdges e (Ω e) p) := by
  have h := (P.mem_denseProfiles_iff_relativeDensity e (hH e)
    (P.PolyadRegular e (Ω e) (H e) (test e) δ) hτ p).mp hp
  exact ⟨h.1, P.cellEdges_nonempty_of_mem_denseProfiles e (hH e)
    (P.PolyadRegular e (Ω e) (H e) (test e) δ) hp, h.2⟩

/-- Actual test density, balanced polyad counts and a bound on actual
irregular mass give a uniformly dense reduced graph of regular polyads. -/
theorem regularReduced_uniformDense_of_balanced
    (Ω H : ∀ e : Face k I, Finset (LocalVertices V e.val))
    (test : ∀ e : Face k I, P.Profile e → Finset (LocalVertices V e.val) → Prop)
    (B err : Face k I → ℝ) {δ τ d ξ η β γ : ℝ}
    (hτ : 0 ≤ τ) (hdτ : τ ≤ d) (hη : 0 < 1 + η)
    (hH : ∀ e, H e ⊆ Ω e) (hB : ∀ e, 0 < B e)
    (hupper : ∀ e (p : P.Profile e),
      ((P.cellEdges e (Ω e) p).card : ℝ) ≤ (1 + η) * B e)
    (hlower : ∀ e, (1 - ξ) * B e * (Fintype.card (P.Profile e) : ℝ) ≤
      ((Ω e).card : ℝ))
    (hdense : ∀ e, d * ((Ω e).card : ℝ) - err e ≤ ((H e).card : ℝ))
    (herr : ∀ e, err e ≤ γ * B e * (Fintype.card (P.Profile e) : ℝ))
    (hirreg : ∀ e, P.irregularMass e (Ω e)
      (P.PolyadRegular e (Ω e) (H e) (test e) δ) ≤
        β * B e * (Fintype.card (P.Profile e) : ℝ)) :
    (P.regularReduced Ω H test δ τ).UniformDense
      (((d - τ) * (1 - ξ) - γ - β) / (1 + η)) :=
  P.toReduced_uniformDense_of_balanced Ω H
    (fun e => P.PolyadRegular e (Ω e) (H e) (test e) δ)
    B err hτ hdτ hη hH hB hupper hlower hdense herr hirreg

end SingletonTransfer.Regularity.FacePartition
