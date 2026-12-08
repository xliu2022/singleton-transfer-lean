module

public import SingletonTransfer.Structure.EditDistance
public import Mathlib.Data.Finset.Prod

/-!
# Pair degrees are controlled by actual edge edits

Every changed `k`-edge contributes to exactly `k.descFactorial 2` ordered pairs.
Double-counting these incidences yields the finite L1 bound used to recover
root classes from an edit comparison.  The diagonal is assigned degree zero.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators symmDiff

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def pairEdges (G : KGraph k V) (x y : V) : Finset (Finset V) :=
  G.edges.filter (fun e => (x, y) ∈ e.offDiag)

def pairCodegree (G : KGraph k V) (x y : V) : ℕ := (pairEdges G x y).card

omit [Fintype V] in
@[simp] theorem mem_pairEdges (G : KGraph k V) (x y : V) (e : Finset V) :
    e ∈ pairEdges G x y ↔ e ∈ G.edges ∧ x ∈ e ∧ y ∈ e ∧ x ≠ y := by
  simp [pairEdges]

omit [Fintype V] in
@[simp] theorem pairCodegree_self (G : KGraph k V) (x : V) : pairCodegree G x x = 0 := by
  simp [pairCodegree, pairEdges]

omit [Fintype V] in
theorem pairCodegree_comm (G : KGraph k V) (x y : V) :
    pairCodegree G x y = pairCodegree G y x := by
  unfold pairCodegree
  congr 1
  ext e
  simp only [mem_pairEdges]
  tauto

private theorem sum_card_pairFilters (T : Finset (Finset V)) :
    ∑ p : V × V, (T.filter (fun e => p ∈ e.offDiag)).card =
      ∑ e ∈ T, e.offDiag.card := by
  calc
    _ = ∑ p : V × V, ∑ e ∈ T, if p ∈ e.offDiag then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro p _
      simp only [Finset.card_eq_sum_ones, Finset.sum_filter]
    _ = ∑ e ∈ T, ∑ p : V × V, if p ∈ e.offDiag then 1 else 0 := Finset.sum_comm
    _ = _ := by
      apply Finset.sum_congr rfl
      intro e _
      rw [← Finset.sum_filter]
      have hfilter : (Finset.univ.filter (fun p : V × V => p ∈ e.offDiag)) = e.offDiag := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [hfilter]
      simp

theorem sum_pairCodegree (G : KGraph k V) :
    ∑ p : V × V, pairCodegree G p.1 p.2 = k.descFactorial 2 * G.edges.card := by
  change (∑ p : V × V, (G.edges.filter (fun e => p ∈ e.offDiag)).card) = _
  rw [sum_card_pairFilters]
  have he : ∀ e ∈ G.edges, e.offDiag.card = k.descFactorial 2 := by
    intro e he
    simp [Finset.offDiag_card, G.uniform e he, Nat.descFactorial_succ, Nat.sub_mul]
  calc
    _ = ∑ _e ∈ G.edges, k.descFactorial 2 := Finset.sum_congr rfl he
    _ = _ := by simp [Nat.mul_comm]

omit [Fintype V] in
theorem pairEdges_symmDiff (G H : KGraph k V) (x y : V) :
    pairEdges G x y ∆ pairEdges H x y =
      (G.edges ∆ H.edges).filter (fun e => (x, y) ∈ e.offDiag) := by
  ext e
  simp only [pairEdges, Finset.mem_symmDiff, Finset.mem_filter]
  tauto

omit [Fintype V] in
theorem abs_pairCodegree_sub_le (G H : KGraph k V) (x y : V) :
    |(pairCodegree G x y : ℝ) - pairCodegree H x y| ≤
      ((G.edges ∆ H.edges).filter (fun e => (x, y) ∈ e.offDiag)).card := by
  have h := SingletonTransfer.Regularity.abs_card_sub_card_le_symmDiff
    (pairEdges G x y) (pairEdges H x y)
  rwa [pairEdges_symmDiff] at h

/-- Total variation of the unnormalized pair degrees is bounded by the
number of changed edges times the exact number of ordered pairs in an edge. -/
theorem sum_abs_pairCodegree_sub_le (G H : KGraph k V) :
    (∑ p : V × V, |(pairCodegree G p.1 p.2 : ℝ) - pairCodegree H p.1 p.2|) ≤
      (k.descFactorial 2 : ℝ) * edgeDisagreement G H := by
  have he : ∀ e ∈ G.edges ∆ H.edges, e.offDiag.card = k.descFactorial 2 := by
    intro e he
    have huniform : e.card = k := by
      rcases Finset.mem_symmDiff.mp he with ⟨hG, _⟩ | ⟨hH, _⟩
      · exact G.uniform e hG
      · exact H.uniform e hH
    simp [Finset.offDiag_card, huniform, Nat.descFactorial_succ, Nat.sub_mul]
  have hcount : (∑ p : V × V,
      ((G.edges ∆ H.edges).filter (fun e => p ∈ e.offDiag)).card) =
      k.descFactorial 2 * edgeDisagreement G H := by
    rw [sum_card_pairFilters]
    calc
      _ = ∑ _e ∈ G.edges ∆ H.edges, k.descFactorial 2 := Finset.sum_congr rfl he
      _ = _ := by simp [edgeDisagreement, Nat.mul_comm]
  calc
    _ ≤ ∑ p : V × V,
        (((G.edges ∆ H.edges).filter (fun e => p ∈ e.offDiag)).card : ℝ) :=
      Finset.sum_le_sum (fun p _ => abs_pairCodegree_sub_le G H p.1 p.2)
    _ = _ := by exact_mod_cast hcount

/-- Conditional edge-completion probability for a pair of distinct vertices.
Repeated completion vertices contribute zero, as in the manuscript. -/
def normalizedPairDegree (G : KGraph k V) (x y : V) : ℝ :=
  ((k - 2).factorial : ℝ) / (Fintype.card V : ℝ) ^ (k - 2) * pairCodegree G x y

@[simp] theorem normalizedPairDegree_self (G : KGraph k V) (x : V) :
    normalizedPairDegree G x x = 0 := by
  simp [normalizedPairDegree]

theorem normalizedPairDegree_nonneg (G : KGraph k V) (x y : V) :
    0 ≤ normalizedPairDegree G x y := by
  unfold normalizedPairDegree
  positivity

theorem normalizedPairDegree_comm (G : KGraph k V) (x y : V) :
    normalizedPairDegree G x y = normalizedPairDegree G y x := by
  simp only [normalizedPairDegree, pairCodegree_comm]

/-- Averaging pair-degree discrepancies loses at most the labelled edge-edit
distance.  The factor `k!` is retained exactly. -/
theorem mean_abs_normalizedPairDegree_sub_le (G H : KGraph k V)
    (hk : 2 ≤ k) :
    (∑ p : V × V, |normalizedPairDegree G p.1 p.2 - normalizedPairDegree H p.1 p.2|) /
        (Fintype.card V : ℝ) ^ 2 ≤ labeledEditDistance G H := by
  let c : ℝ := ((k - 2).factorial : ℝ) / (Fintype.card V : ℝ) ^ (k - 2)
  have hc : 0 ≤ c := by dsimp only [c]; positivity
  have hsum : (∑ p : V × V,
      |normalizedPairDegree G p.1 p.2 - normalizedPairDegree H p.1 p.2|) =
      c * ∑ p : V × V, |(pairCodegree G p.1 p.2 : ℝ) - pairCodegree H p.1 p.2| := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    change |c * _ - c * _| = _
    rw [← mul_sub, abs_mul, abs_of_nonneg hc]
  have hpow : (Fintype.card V : ℝ) ^ (k - 2) * (Fintype.card V : ℝ) ^ 2 =
      (Fintype.card V : ℝ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hk]
  have hfactor : ((k - 2).factorial : ℝ) * k.descFactorial 2 = k.factorial := by
    exact_mod_cast Nat.factorial_mul_descFactorial hk
  rw [hsum]
  calc
    _ ≤ (c * ((k.descFactorial 2 : ℝ) * edgeDisagreement G H)) /
        (Fintype.card V : ℝ) ^ 2 :=
      div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (sum_abs_pairCodegree_sub_le G H) hc) (by positivity)
    _ = labeledEditDistance G H := by
      unfold labeledEditDistance editScale
      dsimp only [c]
      rw [div_mul_eq_mul_div, div_div, hpow]
      rw [← mul_assoc, hfactor]
      ring

/-- One optimal vertex matching controls both edits and the mean pair-degree
discrepancy, so arbitrary relabelling in edit distance is fully accounted for. -/
theorem exists_pairDegree_control (G H : KGraph k V) (hk : 2 ≤ k) :
    ∃ e : Equiv.Perm V,
      labeledEditDistance G (H.relabel e) = editDistance G H ∧
      (∑ p : V × V,
        |normalizedPairDegree G p.1 p.2 - normalizedPairDegree (H.relabel e) p.1 p.2|) /
          (Fintype.card V : ℝ) ^ 2 ≤ editDistance G H := by
  obtain ⟨e, he⟩ := exists_optimal_editDistance G H
  exact ⟨e, he, by simpa only [he] using mean_abs_normalizedPairDegree_sub_le G (H.relabel e) hk⟩

end SingletonTransfer.KGraph
