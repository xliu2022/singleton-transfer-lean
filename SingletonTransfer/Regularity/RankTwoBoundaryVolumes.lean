module

public import SingletonTransfer.Regularity.BalancedProfileMarginals
public import SingletonTransfer.Regularity.UnaryBoundaryRelations
public import SingletonTransfer.Regularity.BoundaryVolumes
public import SingletonTransfer.Regularity.RankTruncation

/-!
# Sharp actual boundary volumes above a balanced pair hierarchy

Marginalizing the actual global profile counts gives local volume
`n^|X| / (a 2)^choose(|X|,2)` with the same relative balance error.
In particular every triple boundary has volume near `n^3 / (a 2)^3`.
Neither local realizability nor local volume is an additional hypothesis.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {a : ℕ → ℕ}

private theorem positive_pair_alphabet (ha1 : a 1 = 1) (ha2 : 0 < a 2) :
    ∀ j ∈ Finset.Icc 1 2, 0 < a j := by
  intro j hj
  have hj' := Finset.mem_Icc.mp hj
  by_cases h : j = 1
  · simpa only [h, ha1] using Nat.zero_lt_one
  · have h : j = 2 := by omega
    simpa only [h] using ha2

/-- Every local profile is realized once global balance has error below
one. The assertion follows from actual marginal counts, without assuming
that this particular local profile already occurs. -/
theorem BalancedProfiles.local_fiber_nonempty {s : ℕ} {P : Labeling V s a} {σ : ℝ}
    (h : BalancedProfiles P σ) (hσ : σ < 1)
    (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (X : Finset I) (p : Profile X s a) : (fiber (P.restrict X) p).Nonempty :=
  (h.restrict ha X).fiber_nonempty hσ p

/-- Exact local profile counts have the nominal local denominator and
retain the original relative error. The ambient index cardinality does
not enter that denominator. -/
theorem BalancedProfiles.rankTwo_local_fiber_estimate
    {P : Labeling V 2 a} {σ : ℝ} (h : BalancedProfiles P σ)
    (ha1 : a 1 = 1) (ha2 : 0 < a 2) {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) = n) (X : Finset I) (p : Profile X 2 a) :
    |((fiber (P.restrict X) p).card : ℝ) -
        (n : ℝ) ^ X.card / (a 2 : ℝ) ^ X.card.choose 2| ≤
      σ * ((n : ℝ) ^ X.card / (a 2 : ℝ) ^ X.card.choose 2) := by
  have hp := (h.restrict (positive_pair_alphabet ha1 ha2) X) p
  have hvertices : Nat.card (∀ i : X, V i.val) = n ^ X.card := by
    simpa only [LocalVertices, Fintype.card_eq_nat_card] using
      LocalVertices.card_eq_pow hsize X
  have hprofiles : Nat.card (Profile X 2 a) = a 2 ^ X.card.choose 2 := by
    have hc := card_profile_rankTwo X a ha1
    simp only [Fintype.card_coe] at hc
    simpa only [Fintype.card_eq_nat_card] using hc
  simpa only [Fintype.card_eq_nat_card, hvertices, hprofiles, Nat.cast_pow] using hp

/-- Both sides of the actual local volume estimate are uniform in the
selected profile, including profiles whose realization was not supplied. -/
theorem BalancedProfiles.rankTwo_local_fiber_bounds
    {P : Labeling V 2 a} {σ : ℝ} (h : BalancedProfiles P σ)
    (ha1 : a 1 = 1) (ha2 : 0 < a 2) {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) = n) (X : Finset I) (p : Profile X 2 a) :
    (1 - σ) * ((n : ℝ) ^ X.card / (a 2 : ℝ) ^ X.card.choose 2) ≤
        (fiber (P.restrict X) p).card ∧
      ((fiber (P.restrict X) p).card : ℝ) ≤
        (1 + σ) * ((n : ℝ) ^ X.card / (a 2 : ℝ) ^ X.card.choose 2) := by
  have hb := abs_le.mp (h.rankTwo_local_fiber_estimate ha1 ha2 hsize X p)
  constructor <;> nlinarith only [hb.1, hb.2]

/-- The positive relative floor for every actual triple boundary. -/
def rankTwoTripleDensityFloor (M : ℕ) (σ : ℝ) : ℝ := (1 - σ) / (M : ℝ) ^ 3

theorem rankTwoTripleDensityFloor_pos {M : ℕ} (hM : 0 < M) {σ : ℝ} (hσ : σ < 1) :
    0 < rankTwoTripleDensityFloor M σ :=
  div_pos (sub_pos.mpr hσ) (pow_pos (Nat.cast_pos.mpr hM) 3)

/-- Every local rank-two profile on a triple has the sharp lower volume
needed for actual rank-three splitting, and is genuinely nonempty. -/
theorem BalancedProfiles.rankTwo_triple_labelCell_volume
    {P : Labeling V 2 a} {σ : ℝ} (h : BalancedProfiles P σ)
    (ha1 : a 1 = 1) (ha2 : 0 < a 2) (hσ : σ < 1) {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) = n)
    (e : Face 3 I) (p : Profile e.val 2 a) :
    rankTwoTripleDensityFloor (a 2) σ * (n : ℝ) ^ 3 ≤
        (labelCell (ofAssignment (P.restrict e.val)) p).card ∧
      (labelCell (ofAssignment (P.restrict e.val)) p).Nonempty := by
  rw [local_labelCell_eq_fiber]
  refine ⟨?_, h.local_fiber_nonempty hσ (positive_pair_alphabet ha1 ha2) e.val p⟩
  have hb := (h.rankTwo_local_fiber_bounds ha1 ha2 hsize e.val p).1
  simp only [e.property] at hb
  convert hb using 1
  norm_num [rankTwoTripleDensityFloor]
  ring

/-- On a triple, a rank-two relation is its actual full lower boundary.
Its nominal density is `1/(a 2)^3`, with relative error `σ`, and its
strict positive floor is derived from the same global profile balance. -/
theorem BalancedProfiles.rankTwo_triple_boundary_estimate
    {P : Labeling V 2 a} {σ : ℝ} (h : BalancedProfiles P σ)
    (ha1 : a 1 = 1) (ha2 : 0 < a 2) (hσ : σ < 1) {n : ℕ}
    (hsize : ∀ i, Fintype.card (V i) = n)
    (e : Face 3 I) (p : Profile I 2 a) :
    |((lowerDomain (relation P p) e.val).card : ℝ) - (n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3| ≤
        σ * ((n : ℝ) ^ 3 / (a 2 : ℝ) ^ 3) ∧
      rankTwoTripleDensityFloor (a 2) σ * (n : ℝ) ^ 3 ≤
        (lowerDomain (relation P p) e.val).card ∧
      (lowerDomain (relation P p) e.val).Nonempty := by
  rw [lowerDomain_eq_relation_of_rank_lt P p e.val (by rw [e.property]; decide),
    ← fiber_restrict_eq_relation P p e.val]
  have hv := h.rankTwo_triple_labelCell_volume ha1 ha2 hσ hsize e (restrictProfile p e.val)
  rw [local_labelCell_eq_fiber] at hv
  refine ⟨?_, hv⟩
  have hb := h.rankTwo_local_fiber_estimate ha1 ha2 hsize e.val (restrictProfile p e.val)
  simpa only [e.property, show Nat.choose 3 2 = 3 by decide] using hb

end SingletonTransfer.Regularity.ComplexPartition
