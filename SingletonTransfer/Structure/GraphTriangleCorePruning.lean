module

public import SingletonTransfer.Structure.GraphTriangleCorePruningCount
public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Data.Rat.Floor

/-!
# Removing few low-degree vertices from a near-Turán K₄-free graph

If `η n ≥ 2` and `e(G) ≥ (1/3 - η²/4)n²`, fewer than `η n`
vertices have degree below `(2/3 - η)n`.  Deleting exactly those vertices
leaves an actual induced graph of minimum degree at least `(2/3 - 2η)n`.
All counts refer to the original finite graph; no stability assertion is
assumed in the proof.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure

open SimpleGraph
open scoped BigOperators

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
  (G : SimpleGraph V) [DecidableRel G.Adj]

/-- The original vertices whose original degree is below the chosen threshold. -/
def lowDegreeVertices (η : ℝ) : Finset V :=
  Finset.univ.filter (fun v => (G.degree v : ℝ) < (2 / 3 - η) * Fintype.card V)

def highDegreeVertices (η : ℝ) : Finset V := Finset.univ \ lowDegreeVertices G η

omit [DecidableEq V] in
@[simp] theorem mem_lowDegreeVertices (η : ℝ) (v : V) :
    v ∈ lowDegreeVertices G η ↔ (G.degree v : ℝ) < (2 / 3 - η) * Fintype.card V := by
  simp only [lowDegreeVertices, Finset.mem_filter, Finset.mem_univ, true_and]

@[simp] theorem mem_highDegreeVertices (η : ℝ) (v : V) :
    v ∈ highDegreeVertices G η ↔ (2 / 3 - η) * Fintype.card V ≤ (G.degree v : ℝ) := by
  simp only [highDegreeVertices, Finset.mem_sdiff, Finset.mem_univ,
    mem_lowDegreeVertices, true_and, not_lt]

theorem compl_highDegreeVertices (η : ℝ) :
    Finset.univ \ highDegreeVertices G η = lowDegreeVertices G η := by
  ext v
  simp only [highDegreeVertices, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not]

/-- Deleting any specified set of low-degree vertices forces a quantitative
deficit from the K₄-free Turán upper bound. -/
theorem k4Free_lowDegree_subset_deficit (h4 : G.CliqueFree 4) (T : Finset V)
    {η δ : ℝ}
    (hdense : (Fintype.card V : ℝ) ^ 2 / 3 - δ * (Fintype.card V : ℝ) ^ 2 ≤
      G.edgeFinset.card)
    (hT : ∀ v ∈ T, (G.degree v : ℝ) ≤ (2 / 3 - η) * Fintype.card V) :
    η * T.card * Fintype.card V - (T.card : ℝ) ^ 2 / 3 ≤
      δ * (Fintype.card V : ℝ) ^ 2 := by
  have hcount := k4Free_card_edgeFinset_le_remaining_square_add_deleted_degrees G h4
    (Finset.univ \ T)
  have hdouble : Finset.univ \ (Finset.univ \ T) = T := by ext v; simp
  rw [hdouble] at hcount
  have hcardNat := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ T)
  rw [Finset.card_univ] at hcardNat
  have hcard : ((Finset.univ \ T).card : ℝ) = (Fintype.card V : ℝ) - T.card := by
    have hh : ((Finset.univ \ T).card : ℝ) + T.card = Fintype.card V := by
      exact_mod_cast hcardNat
    linarith
  rw [hcard] at hcount
  have hsum : (∑ v ∈ T, (G.degree v : ℝ)) ≤
      T.card * ((2 / 3 - η) * Fintype.card V) := by
    calc
      _ ≤ ∑ _v ∈ T, ((2 : ℝ) / 3 - η) * Fintype.card V := Finset.sum_le_sum hT
      _ = _ := by simp
  nlinarith

/-- The set to delete is explicitly the low-degree set in the original graph. -/
theorem lowDegreeVertices_card_lt (h4 : G.CliqueFree 4) {η : ℝ} (hη : 0 < η)
    (hsize : 2 ≤ η * Fintype.card V)
    (hdense : (1 / 3 - η ^ 2 / 4) * (Fintype.card V : ℝ) ^ 2 ≤ G.edgeFinset.card) :
    ((lowDegreeVertices G η).card : ℝ) < η * Fintype.card V := by
  let b : ℕ := ⌊η * Fintype.card V⌋₊
  have hx : 0 ≤ η * (Fintype.card V : ℝ) :=
    mul_nonneg hη.le (Nat.cast_nonneg _)
  have hbupper : (b : ℝ) ≤ η * Fintype.card V := Nat.floor_le hx
  have hblower : η * Fintype.card V / 2 ≤ (b : ℝ) := by
    have hfloor := Nat.lt_floor_add_one (η * (Fintype.card V : ℝ))
    change η * (Fintype.card V : ℝ) < (b : ℝ) + 1 at hfloor
    linarith
  by_contra hbad
  have hbcard : b ≤ (lowDegreeVertices G η).card := by
    have hreal : (b : ℝ) ≤ (lowDegreeVertices G η).card :=
      hbupper.trans (le_of_not_gt hbad)
    exact_mod_cast hreal
  obtain ⟨T, hT, hTcard⟩ := Finset.exists_subset_card_eq hbcard
  have hdef := k4Free_lowDegree_subset_deficit G h4 T (δ := η ^ 2 / 4)
    (by nlinarith [hdense])
    (fun v hv => ((mem_lowDegreeVertices G η v).mp (hT hv)).le)
  rw [hTcard] at hdef
  have hp₁ : 0 ≤ (b : ℝ) * (η * Fintype.card V - b) :=
    mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hbupper)
  have hp₂ : 0 ≤ (η * (Fintype.card V : ℝ)) * (2 * b - η * Fintype.card V) :=
    mul_nonneg hx (by linarith)
  have hp₃ : 0 < (η * (Fintype.card V : ℝ)) ^ 2 :=
    sq_pos_of_pos (by linarith)
  nlinarith

theorem highDegreeVertices_card_gt (h4 : G.CliqueFree 4) {η : ℝ} (hη : 0 < η)
    (hsize : 2 ≤ η * Fintype.card V)
    (hdense : (1 / 3 - η ^ 2 / 4) * (Fintype.card V : ℝ) ^ 2 ≤ G.edgeFinset.card) :
    (1 - η) * Fintype.card V < ((highDegreeVertices G η).card : ℝ) := by
  have hc := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (lowDegreeVertices G η))
  rw [Finset.card_univ] at hc
  have hr : ((highDegreeVertices G η).card : ℝ) + (lowDegreeVertices G η).card =
      Fintype.card V := by exact_mod_cast hc
  have hbad := lowDegreeVertices_card_lt G h4 hη hsize hdense
  nlinarith

/-- The actual induced graph retains the asserted degree at every retained vertex. -/
theorem highDegreeVertices_induced_degree_lower (h4 : G.CliqueFree 4) {η : ℝ} (hη : 0 < η)
    (hsize : 2 ≤ η * Fintype.card V)
    (hdense : (1 / 3 - η ^ 2 / 4) * (Fintype.card V : ℝ) ^ 2 ≤ G.edgeFinset.card)
    (v : (highDegreeVertices G η : Set V)) :
    (2 / 3 - 2 * η) * Fintype.card V ≤
      ((G.induce (highDegreeVertices G η : Set V)).degree v : ℝ) := by
  have hcount := degree_le_induced_degree_add_deleted G (highDegreeVertices G η) v
  rw [compl_highDegreeVertices] at hcount
  have hr : (G.degree v.val : ℝ) ≤
      (G.induce (highDegreeVertices G η : Set V)).degree v + (lowDegreeVertices G η).card := by
    exact_mod_cast hcount
  have hv := (mem_highDegreeVertices G η v.val).mp v.property
  have hbad := lowDegreeVertices_card_lt G h4 hη hsize hdense
  nlinarith

/-- Normalize the surviving graph by its own, actual number of vertices. -/
theorem highDegreeVertices_induced_degree_lower_normalized (h4 : G.CliqueFree 4) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 3) (hsize : 2 ≤ η * Fintype.card V)
    (hdense : (1 / 3 - η ^ 2 / 4) * (Fintype.card V : ℝ) ^ 2 ≤ G.edgeFinset.card)
    (v : (highDegreeVertices G η : Set V)) :
    (2 / 3 - 2 * η) * Fintype.card (highDegreeVertices G η : Set V) ≤
      ((G.induce (highDegreeVertices G η : Set V)).degree v : ℝ) := by
  have hcard : Fintype.card (highDegreeVertices G η : Set V) ≤ Fintype.card V :=
    Fintype.card_subtype_le _
  have hcardReal : (Fintype.card (highDegreeVertices G η : Set V) : ℝ) ≤ Fintype.card V := by
    exact_mod_cast hcard
  have hcoef : 0 ≤ (2 : ℝ) / 3 - 2 * η := by linarith
  exact (mul_le_mul_of_nonneg_left hcardReal hcoef).trans
    (highDegreeVertices_induced_degree_lower G h4 hη hsize hdense v)

/-- An explicit finite pruning conclusion, normalized by the surviving order. -/
theorem exists_highDegree_induced_subgraph (h4 : G.CliqueFree 4) {η : ℝ}
    (hη : 0 < η) (hηsmall : η ≤ 1 / 3) (hsize : 2 ≤ η * Fintype.card V)
    (hdense : (1 / 3 - η ^ 2 / 4) * (Fintype.card V : ℝ) ^ 2 ≤ G.edgeFinset.card) :
    ∃ R : Finset V,
      (1 - η) * Fintype.card V < (R.card : ℝ) ∧
      ((Finset.univ \ R).card : ℝ) < η * Fintype.card V ∧
      (G.induce (R : Set V)).CliqueFree 4 ∧
      ∀ v : (R : Set V),
        (2 / 3 - 2 * η) * R.card ≤ ((G.induce (R : Set V)).degree v : ℝ) := by
  refine ⟨highDegreeVertices G η, highDegreeVertices_card_gt G h4 hη hsize hdense, ?_,
    k4Free_induce_finset G h4 _, ?_⟩
  · rw [compl_highDegreeVertices]
    exact lowDegreeVertices_card_lt G h4 hη hsize hdense
  · intro v
    have h := highDegreeVertices_induced_degree_lower_normalized G h4 hη hηsmall hsize hdense v
    have hc : Fintype.card (highDegreeVertices G η : Set V) = (highDegreeVertices G η).card :=
      Fintype.card_of_subtype _ (fun _ => Iff.rfl)
    rwa [hc] at h

end SingletonTransfer.Structure
