module

public import SingletonTransfer.Regularity.TopFacePartition
public import SingletonTransfer.Regularity.RankCompletionErrorBudget

/-!
# Actual cell and boundary volumes over a common lower profile

Global balance gives the exact local profile denominator. Every reduced
tuple above a fixed lower profile has the same nominal volume. Summing
these genuine disjoint cells also gives the corresponding lower-boundary
volume, without any independent boundary-size assumption.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {s r n : ℕ} {a : ℕ → ℕ}

/-- The numerical nominal volume of a full hierarchy cell on one upper face. -/
def topCellVolume (r : ℕ) (a : ℕ → ℕ) (n : ℕ) : ℝ :=
  (n : ℝ) ^ (r + 2) / (∏ j ∈ Finset.Icc 1 (r + 1), a j ^ (r + 2).choose j : ℕ)

theorem topCellVolume_pos (r : ℕ) (a : ℕ → ℕ) {n : ℕ} (hn : 0 < n)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j) : 0 < topCellVolume r a n := by
  have hcard : 0 < ∏ j ∈ Finset.Icc 1 (r + 1), a j ^ (r + 2).choose j :=
    Finset.prod_pos fun j hj => pow_pos (ha j hj) _
  exact div_pos (pow_pos (Nat.cast_pos.mpr hn) _) (Nat.cast_pos.mpr hcard)

/-- Marginalization retains the local numerical denominator and the same
relative error, on every actual set of indices. -/
theorem BalancedProfiles.local_fiber_bounds_by_rank
    {P : Labeling V s a} {σ : ℝ} (h : BalancedProfiles P σ)
    (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (hsize : ∀ i, Fintype.card (V i) = n) (X : Finset I) (p : Profile X s a) :
    (1 - σ) * ((n : ℝ) ^ X.card / (∏ j ∈ Finset.Icc 1 s, a j ^ X.card.choose j : ℕ)) ≤
        (fiber (P.restrict X) p).card ∧
      ((fiber (P.restrict X) p).card : ℝ) ≤
        (1 + σ) * ((n : ℝ) ^ X.card / (∏ j ∈ Finset.Icc 1 s, a j ^ X.card.choose j : ℕ)) := by
  have hb := (h.restrict ha X).bounds p
  simp only [Fintype.card_eq_nat_card] at hb
  have hvertices : Nat.card (∀ i : X, V i.val) = n ^ X.card := by
    simpa only [LocalVertices, Fintype.card_eq_nat_card] using
      LocalVertices.card_eq_pow hsize X
  have hprofiles : Nat.card (Profile X s a) =
      ∏ j ∈ Finset.Icc 1 s, a j ^ X.card.choose j := by
    have hX : Nat.card X = X.card := by rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    simpa only [Fintype.card_eq_nat_card, hX] using card_profile X s a
  simpa only [hvertices, hprofiles, Nat.cast_pow] using hb

variable [LinearOrder I]
  (P : Labeling V (r + 1) a) (hatop : 0 < a (r + 1))
  (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))

/-- Every independently specified top tuple has the actual full-profile
volume above the same prescribed coherent lower profile. -/
theorem BalancedProfiles.topFacePartition_cellEdges_bounds
    {σ : ℝ} (h : BalancedProfiles P σ)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (p : Profile I r a) (e : Face (r + 2) I)
    (z : (P.topFacePartition hatop hsurj).Profile e) :
    (1 - σ) * topCellVolume r a n ≤
        ((P.topFacePartition hatop hsurj).cellEdges e
          (relation (P.truncate (Nat.le_succ r)) p e.val) z).card ∧
      (((P.topFacePartition hatop hsurj).cellEdges e
          (relation (P.truncate (Nat.le_succ r)) p e.val) z).card : ℝ) ≤
        (1 + σ) * topCellVolume r a n := by
  obtain ⟨p', _htrunc, hcell⟩ := topFacePartition_exists_profile_cell P hatop hsurj p e z
  rw [hcell, ← fiber_restrict_eq_relation]
  simpa only [topCellVolume, e.property] using
    h.local_fiber_bounds_by_rank ha hsize e.val (restrictProfile p' e.val)

/-- Summing actual disjoint top cells gives the same relative bound on
the entire fixed lower boundary, with its full top-section multiplicity. -/
theorem BalancedProfiles.topFacePartition_boundary_bounds
    {σ : ℝ} (h : BalancedProfiles P σ)
    (ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < a j)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (p : Profile I r a) (e : Face (r + 2) I) :
    (1 - σ) * topCellVolume r a n *
        Fintype.card ((P.topFacePartition hatop hsurj).Profile e) ≤
      (relation (P.truncate (Nat.le_succ r)) p e.val).card ∧
    ((relation (P.truncate (Nat.le_succ r)) p e.val).card : ℝ) ≤
      (1 + σ) * topCellVolume r a n *
        Fintype.card ((P.topFacePartition hatop hsurj).Profile e) := by
  let A := P.topFacePartition hatop hsurj
  let Ω := relation (P.truncate (Nat.le_succ r)) p e.val
  have hlo := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset (A.Profile e))) =>
    (h.topFacePartition_cellEdges_bounds P hatop hsurj ha hsize p e z).1
  have hup := Finset.sum_le_sum fun z (_ : z ∈ (Finset.univ : Finset (A.Profile e))) =>
    (h.topFacePartition_cellEdges_bounds P hatop hsurj ha hsize p e z).2
  rw [A.sum_cast_card_cellEdges] at hlo hup
  constructor
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hlo
  · simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm] using hup

end SingletonTransfer.Regularity.ComplexPartition
