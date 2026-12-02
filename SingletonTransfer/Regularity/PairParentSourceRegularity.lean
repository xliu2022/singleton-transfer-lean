module

public import SingletonTransfer.Regularity.UnaryParentSourceRegularity
public import SingletonTransfer.Regularity.FaceTestCount

/-!
# Explicit graph source regularity on equal actual child blocks

If every old class has order `n`, every child class has order `h`, and
`n ≤ 2*K*h`, then each actual child pair has at least the fraction
`1/(2*K)^2` of any containing old unary-profile relation. The source error
below depends only on this pointwise block parameter and the requested
child source error; it does not depend on a later uniform host bound.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

universe u v w

attribute [local instance] Classical.propDecidable

/-- A pointwise old source tolerance sufficient for actual child pairs. -/
def pairParentSourceTolerance (K : ℕ) (ε : ℝ) : ℝ :=
  min (1 / (2 * (K : ℝ)) ^ 2) (ε * (1 / (2 * (K : ℝ)) ^ 2) / 2)

theorem pairParentSourceTolerance_pos {K : ℕ} (hK : 0 < K)
    {ε : ℝ} (hε : 0 < ε) : 0 < pairParentSourceTolerance K ε := by
  unfold pairParentSourceTolerance
  positivity

/-- The explicit pointwise tolerance covers both the threshold loss and
the density recentering loss. -/
theorem pairParentSourceTolerance_budget {K : ℕ} (hK : 0 < K)
    {δ ε : ℝ} (hε : 0 < ε) (hδ : δ ≤ pairParentSourceTolerance K ε) :
    δ ≤ 1 / (2 * (K : ℝ)) ^ 2 ∧
      max (δ / (1 / (2 * (K : ℝ)) ^ 2)) (2 * δ) ≤ ε := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have hα : (0 : ℝ) < 1 / (2 * (K : ℝ)) ^ 2 := by positivity
  have hα1 : (1 : ℝ) / (2 * (K : ℝ)) ^ 2 ≤ 1 := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < (2 * (K : ℝ)) ^ 2)).mpr
    nlinarith
  have h₁ := hδ.trans (min_le_left _ _)
  have h₂ := hδ.trans (min_le_right _ _)
  refine ⟨h₁, max_le ?_ ?_⟩
  · apply (div_le_iff₀ hα).mpr
    exact h₂.trans (by nlinarith)
  · have hmul := mul_le_mul_of_nonneg_left hα1 hε.le
    linarith

namespace ComplexPartition

open PartiteComplex LocalVertices FacePartition

variable {I : Type u} {J : Type w} [Fintype I] [Fintype J]
  {V : I → Type v} {W : J → Type v}
  [∀ i, Fintype (V i)] [∀ j, Fintype (W j)] {a : ℕ → ℕ}

local instance pairParentSourceDecEqI : DecidableEq I := Classical.decEq _
local instance pairParentSourceDecEqJ : DecidableEq J := Classical.decEq _

omit [Fintype J] in
/-- Equal actual block sizes give the required slice-volume floor for
every old unary-profile cell, without assuming it has positive density. -/
theorem pair_parent_relation_volume
    (P : Labeling V 1 a) (τ : J → I) {n h K : ℕ}
    (hsize : ∀ i, Fintype.card (V i) = n)
    (hchild : ∀ j, Fintype.card (W j) = h)
    (hK : 0 < K) (hn : n ≤ 2 * K * h)
    (e : Face 2 J) (hX : Set.InjOn τ (↑e.val : Set J))
    (p : Profile I 1 a) :
    (1 / (2 * (K : ℝ)) ^ 2) * ((relation P p (e.val.image τ)).card : ℝ) ≤
      Fintype.card (LocalVertices W e.val) := by
  have hcard : ((relation P p (e.val.image τ)).card : ℝ) ≤ (n : ℝ) ^ 2 := by
    calc
      _ ≤ (Fintype.card (LocalVertices V (e.val.image τ)) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_univ _)
      _ = (n : ℝ) ^ 2 := by
        rw [LocalVertices.card_eq_pow hsize, Finset.card_image_of_injOn hX,
          e.property, Nat.cast_pow]
  rw [LocalVertices.card_eq_pow hchild, e.property, Nat.cast_pow]
  have hn' : (n : ℝ) ≤ (2 * (K : ℝ)) * h := by exact_mod_cast hn
  have hpow : (n : ℝ) ^ 2 ≤ (2 * (K : ℝ)) ^ 2 * (h : ℝ) ^ 2 := by
    have ht := mul_self_le_mul_self (Nat.cast_nonneg n) hn'
    nlinarith only [ht]
  have hden : (0 : ℝ) < (2 * (K : ℝ)) ^ 2 := by positivity
  calc
    _ ≤ (1 / (2 * (K : ℝ)) ^ 2) * (n : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_left hcard (by positivity)
    _ = (n : ℝ) ^ 2 / (2 * (K : ℝ)) ^ 2 := by ring
    _ ≤ (h : ℝ) ^ 2 := (div_le_iff₀ hden).mpr (by nlinarith only [hpow])

variable [LinearOrder I] [LinearOrder J] {c q : ℕ}

/-- Actual monochromatic equal child blocks produce one everywhere-regular
graph source, with a tolerance chosen from `K` before any host bound. -/
theorem regularOn_parentColourPullback_pair
    (P : Labeling V 1 a) (τ : J → I) (ι : ∀ j, W j ↪ V (τ j))
    (ℓ : J → Fin (a 1))
    (hmono : ∀ j x, P.unaryColour (τ j) (ι j x) = ℓ j)
    (p₀ : Profile I 1 a)
    (g : ∀ e : Face 2 I, LocalVertices V e.val → Fin c) (c₀ : Fin c)
    {n h K : ℕ} (hsize : ∀ i, Fintype.card (V i) = n)
    (hchild : ∀ j, Fintype.card (W j) = h) (hK : 0 < K) (hn : n ≤ 2 * K * h)
    (hq : 0 < q) {δ ε : ℝ}
    (hreg : ∀ (e : Face 2 I) (p : Profile I 1 a) (j : Fin c),
      RegularOn ((relation P p e.val).filter (fun x => g e x = j))
        (relation P p e.val) (FaceTest q e)
        (relativeDensity ((relation P p e.val).filter (fun x => g e x = j))
          (relation P p e.val)) δ)
    (hδ : 0 ≤ δ) (hε : 0 < ε) (hsmall : δ ≤ pairParentSourceTolerance K ε) :
    ∀ (e : Face 2 J) (j : Fin c),
      RegularOn (labelCell (parentColourPullback τ ι g c₀ e) j) Finset.univ
        (FaceTest q e)
        (relativeDensity (labelCell (parentColourPullback τ ι g c₀ e) j) Finset.univ) ε := by
  obtain ⟨hδα, hbudget⟩ := pairParentSourceTolerance_budget hK hε hsmall
  exact regularOn_parentColourPullback_unary P τ ι ℓ hmono p₀ g c₀ le_rfl hq
    hreg hδ (by positivity) hδα hε hbudget
    (fun e hX p => pair_parent_relation_volume P τ hsize hchild hK hn e hX p)

end ComplexPartition

end SingletonTransfer.Regularity
