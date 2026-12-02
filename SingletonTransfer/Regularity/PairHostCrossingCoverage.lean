module

public import SingletonTransfer.Regularity.PairHostGeometry
public import Mathlib.Data.Nat.Choose.Cast

/-!
# Actual crossing-domain coverage in the original host

The retained crossing domain is the image of the actual unordered
assignment embedding. Its original-host mass is counted exactly at every
rank. For triples, the genuine complement has mass at most three times
the discarded-vertex budget plus three divided by the retained class
count. No exceptional-event containment is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.PairHostGeometry

open scoped BigOperators
open VertexRefinement WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

variable {Host : Type v} [Fintype Host] [DecidableEq Host]

/-- All actual original-host sets represented by retained crossing assignments. -/
def crossingImage (S : PairHostGeometry.{u, v} Host) (k : ℕ) : Finset (Finset Host) :=
  Finset.univ.image (embeddedAssignmentEdge (k := k) S.embedding)

/-- Exactly the original-host sets with no retained crossing representation.
Non-k-sets belong to this set but have hostEdgeWeight k equal to zero. -/
def omittedCrossing (S : PairHostGeometry.{u, v} Host) (k : ℕ) : Finset (Finset Host) :=
  Finset.univ.filter fun E =>
    ¬ ∃ x : Σ e : Face k S.Index, LocalVertices S.Vertex e.val,
      embeddedAssignmentEdge S.embedding x = E

omit [Fintype Host] in
/-- The actual assignment count has precisely one face and one vertex
choice in each of its k classes. -/
theorem card_crossingImage (S : PairHostGeometry.{u, v} Host) (k : ℕ) :
    (S.crossingImage k).card = (Fintype.card S.Index).choose k * S.order ^ k := by
  rw [crossingImage, Finset.card_image_of_injective _
    (embeddedAssignmentEdge_injective S.embedding), Finset.card_univ, Fintype.card_sigma]
  have hlocal (e : Face k S.Index) :
      Fintype.card (LocalVertices S.Vertex e.val) = S.order ^ k := by
    rw [Fintype.card_pi]
    simp only [S.class_card, Finset.prod_const, Finset.card_univ, Fintype.card_coe,
      e.property]
  simp only [hlocal, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_id,
    Face.card]

/-- Exact mass of the actual retained crossing image, always with the
original-host denominator rather than the retained-domain denominator. -/
theorem mass_crossingImage (S : PairHostGeometry.{u, v} Host) (k : ℕ) :
    mass (hostEdgeWeight k) (S.crossingImage k) =
      (k.factorial : ℝ) * ((Fintype.card S.Index).choose k : ℝ) *
        ((S.order : ℝ) / Fintype.card Host) ^ k := by
  have hcard : Fintype.card
      (Σ e : Face k S.Index, LocalVertices S.Vertex e.val) =
        (Fintype.card S.Index).choose k * S.order ^ k := by
    simpa only [crossingImage, Finset.card_image_of_injective _
      (embeddedAssignmentEdge_injective S.embedding), Finset.card_univ] using
        S.card_crossingImage k
  unfold mass crossingImage
  rw [sum_hostEdgeWeight_image_assignments, Finset.card_univ, hcard]
  simp only [Nat.cast_mul, Nat.cast_pow, div_pow]
  ring

/-- The actual represented and omitted domains partition every host set. -/
theorem mass_omittedCrossing_add_crossingImage (S : PairHostGeometry.{u, v} Host) (k : ℕ) :
    mass (hostEdgeWeight k) (S.omittedCrossing k) +
      mass (hostEdgeWeight k) (S.crossingImage k) =
        mass (hostEdgeWeight (A := Host) k) Finset.univ := by
  have hdis : Disjoint (S.omittedCrossing k) (S.crossingImage k) := by
    apply Finset.disjoint_left.mpr
    intro E hE hcross
    have hno := (Finset.mem_filter.mp hE).2
    obtain ⟨x, _, hx⟩ := Finset.mem_image.mp hcross
    exact hno ⟨x, hx⟩
  have hunion : S.omittedCrossing k ∪ S.crossingImage k = Finset.univ := by
    apply Finset.eq_univ_of_forall
    intro E
    by_cases h : ∃ x : Σ e : Face k S.Index, LocalVertices S.Vertex e.val,
        embeddedAssignmentEdge S.embedding x = E
    · obtain ⟨x, hx⟩ := h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨x, Finset.mem_univ _, hx⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  unfold mass
  rw [← Finset.sum_union hdis, hunion]

private theorem six_choose_three_coverage (m : ℕ) :
    (m : ℝ) ^ 3 - 3 * (m : ℝ) ^ 2 ≤ 6 * (m.choose 3 : ℝ) := by
  by_cases htwo : 2 ≤ m
  · have hd := congrArg (fun n : ℕ => (n : ℝ))
      (Nat.descFactorial_eq_factorial_mul_choose m 3)
    rw [show 3 = 2 + 1 by rfl, Nat.descFactorial_succ] at hd
    simp only [Nat.cast_mul, Nat.cast_sub htwo, Nat.cast_ofNat,
      Nat.cast_descFactorial_two] at hd
    norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat] at hd
    nlinarith only [hd, (show (0 : ℝ) ≤ m from Nat.cast_nonneg m)]
  · have hm : m = 0 ∨ m = 1 := by omega
    rcases hm with rfl | rfl <;> norm_num [Nat.choose]

private theorem triple_crossing_deficit_le {m h N : ℕ} {ρ : ℝ}
    (hm : 0 < m) (hN : 0 < N) (hcount : m * h ≤ N)
    (hretained : (1 - ρ) * (N : ℝ) ≤ (m : ℝ) * h) :
    1 - 6 * (m.choose 3 : ℝ) * ((h : ℝ) / N) ^ 3 ≤
      3 * ρ + 3 / (m : ℝ) := by
  let x : ℝ := (h : ℝ) / N
  let r : ℝ := (m : ℝ) * x
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hNR : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hx : 0 ≤ x := div_nonneg (Nat.cast_nonneg _) hNR.le
  have hr : 0 ≤ r := mul_nonneg hmR.le hx
  have hcountR : (m : ℝ) * h ≤ N := by exact_mod_cast hcount
  have hrOne : r ≤ 1 := by
    dsimp only [r, x]
    rw [← mul_div_assoc]
    exact (div_le_one hNR).mpr hcountR
  have hret : 1 - ρ ≤ r := by
    dsimp only [r, x]
    rw [← mul_div_assoc]
    exact (le_div_iff₀ hNR).mpr hretained
  have hrCube : r ^ 3 ≤ 1 := by
    simpa only [one_pow] using pow_le_pow_left₀ hr hrOne 3
  have hcross : r ^ 3 - 3 * (m : ℝ) ^ 2 * x ^ 3 ≤
      6 * (m.choose 3 : ℝ) * x ^ 3 := by
    calc
      _ = ((m : ℝ) ^ 3 - 3 * (m : ℝ) ^ 2) * x ^ 3 := by dsimp only [r]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (six_choose_three_coverage m) (pow_nonneg hx 3)
  have hcancel : 3 * (m : ℝ) ^ 2 * x ^ 3 = (3 / (m : ℝ)) * r ^ 3 := by
    dsimp only [r]
    field_simp
  have hcorrection : 3 * (m : ℝ) ^ 2 * x ^ 3 ≤ 3 / (m : ℝ) := by
    rw [hcancel]
    simpa only [mul_one] using
      mul_le_mul_of_nonneg_left hrCube (div_nonneg (by norm_num) hmR.le)
  have hdeficit : 1 - r ^ 3 ≤ 3 * (1 - r) := by
    have hp : 0 ≤ (1 - r) ^ 2 * (r + 2) :=
      mul_nonneg (sq_nonneg _) (by linarith only [hr])
    nlinarith only [hp]
  change 1 - 6 * (m.choose 3 : ℝ) * x ^ 3 ≤ _
  linarith only [hcross, hcorrection, hdeficit, hret]

/-- Every actually unrepresented triple is charged in the same original
host measure. The bound covers both discarded vertices and repeated
retained class types, with no extra assumptions on an error containment. -/
theorem mass_omittedCrossing_three_le (S : PairHostGeometry.{u, v} Host)
    {ρ : ℝ} (hdiscard : S.DiscardBudget ρ) :
    mass (hostEdgeWeight 3) (S.omittedCrossing 3) ≤
      3 * ρ + 3 / (Fintype.card S.Index : ℝ) := by
  have hcount : Fintype.card S.Index * S.order ≤ Fintype.card Host := by
    rw [← S.total_card]
    exact Fintype.card_le_of_injective S.embedding S.embedding.injective
  have hretained : (1 - ρ) * (Fintype.card Host : ℝ) ≤
      (Fintype.card S.Index : ℝ) * S.order := by
    simpa only [S.total_card, Nat.cast_mul] using S.retained_card_ge hdiscard
  have hdeficit := triple_crossing_deficit_le S.index_pos S.host_card_pos hcount hretained
  have hsum := S.mass_omittedCrossing_add_crossingImage 3
  rw [S.mass_crossingImage] at hsum
  norm_num only [Nat.factorial, Nat.cast_mul, Nat.cast_ofNat] at hsum
  have htotal : mass (hostEdgeWeight (A := Host) 3) Finset.univ ≤ 1 :=
    sum_hostEdgeWeight_le_one 3
  linarith only [hsum, htotal, hdeficit]

end SingletonTransfer.Regularity.PairHostGeometry
