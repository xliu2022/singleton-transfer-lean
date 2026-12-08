module

public import SingletonTransfer.Structure.EditPairDegree

/-!
# Recovering the data region from pair-degree gaps

This is the exact finite counting step behind the reverse edit estimate.
If both partitions have zero pair degree within root classes and a positive
gap elsewhere, an edge-edit comparison controls the disagreement of their
data regions.  The root relation excludes the diagonal, so its row bound is
the root-class size minus one and no hidden diagonal error is required.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators symmDiff
attribute [local instance] Classical.propDecidable

universe u v w
variable {k : ℕ} {V : Type u} {I : Type v} {J : Type w}
  [Fintype V] [DecidableEq V]

def dataRegion (label : V → Option I) : Finset V :=
  Finset.univ.filter (fun x => label x = none)

def rootRow (label : V → Option I) (x : V) : Finset V :=
  Finset.univ.filter (fun y => x ≠ y ∧ label x = label y ∧ label x ≠ none)

omit [DecidableEq V] in
@[simp] theorem mem_dataRegion (label : V → Option I) (x : V) :
    x ∈ dataRegion label ↔ label x = none := by
  simp [dataRegion]

@[simp] theorem mem_rootRow (label : V → Option I) (x y : V) :
    y ∈ rootRow label x ↔ x ≠ y ∧ label x = label y ∧ label x ≠ none := by
  simp [rootRow]

@[simp] theorem self_not_mem_rootRow (label : V → Option I) (x : V) :
    x ∉ rootRow label x := by simp

theorem mem_rootRow_symm (label : V → Option I) (x y : V) :
    y ∈ rootRow label x ↔ x ∈ rootRow label y := by
  simp only [mem_rootRow]
  constructor
  · rintro ⟨hxy, he, hn⟩
    exact ⟨hxy.symm, he.symm, by rwa [← he]⟩
  · rintro ⟨hxy, he, hn⟩
    exact ⟨hxy.symm, he.symm, by rwa [← he]⟩

theorem rootRow_eq_empty_of_data (label : V → Option I) {x : V}
    (hx : x ∈ dataRegion label) : rootRow label x = ∅ := by
  have h := (mem_dataRegion label x).mp hx
  ext y
  simp [h]

/-- The number of ordered pairs on which the two root equivalence relations
disagree, excluding the diagonal.  Root names are not compared across the
partitions. -/
def rootDisagreement (label : V → Option I) (label' : V → Option J) : ℕ :=
  ∑ x : V, (rootRow label x ∆ rootRow label' x).card

theorem rootDisagreement_comm (label : V → Option I) (label' : V → Option J) :
    rootDisagreement label label' = rootDisagreement label' label := by
  simp only [rootDisagreement, symmDiff_comm]

/-- If every root vertex has at least `m` other vertices in its class, every
misclassified data vertex contributes at least `m` disagreements in its row. -/
theorem dataRegion_card_le_rootDisagreement
    (label : V → Option I) (label' : V → Option J) (m : ℕ)
    (hroot : ∀ x, x ∉ dataRegion label → m ≤ (rootRow label x).card)
    (hroot' : ∀ x, x ∉ dataRegion label' → m ≤ (rootRow label' x).card) :
    m * (dataRegion label ∆ dataRegion label').card ≤ rootDisagreement label label' := by
  have hrow (x : V) (hx : x ∈ dataRegion label ∆ dataRegion label') :
      m ≤ (rootRow label x ∆ rootRow label' x).card := by
    rcases Finset.mem_symmDiff.mp hx with ⟨hx, hx'⟩ | ⟨hx', hx⟩
    · rw [rootRow_eq_empty_of_data label hx]
      have he : (∅ : Finset V) ∆ rootRow label' x = rootRow label' x := by
        ext y
        simp [Finset.mem_symmDiff]
      rw [he]
      exact hroot' x hx'
    · rw [rootRow_eq_empty_of_data label' hx']
      have he : rootRow label x ∆ (∅ : Finset V) = rootRow label x := by
        ext y
        simp [Finset.mem_symmDiff]
      rw [he]
      exact hroot x hx
  calc
    _ = ∑ _x ∈ dataRegion label ∆ dataRegion label', m := by simp [Nat.mul_comm]
    _ ≤ ∑ x ∈ dataRegion label ∆ dataRegion label',
        (rootRow label x ∆ rootRow label' x).card := Finset.sum_le_sum hrow
    _ ≤ ∑ x : V, (rootRow label x ∆ rootRow label' x).card :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => Nat.zero_le _)
    _ = _ := rfl

/-- A finite partition is detected by a gap in normalized pair degrees.
The first clause is the exact zero rule inside a root class; the second is
the lower bound for every other off-diagonal pair. -/
def HasPairDegreeGap (G : KGraph k V) (label : V → Option I) (δ : ℝ) : Prop :=
  (∀ x y, y ∈ rootRow label x → normalizedPairDegree G x y = 0) ∧
    ∀ x y, x ≠ y → y ∉ rootRow label x → δ ≤ normalizedPairDegree G x y

theorem gap_le_pairDegree_difference (G H : KGraph k V)
    (label : V → Option I) (label' : V → Option J) {δ : ℝ}
    (hG : HasPairDegreeGap G label δ) (hH : HasPairDegreeGap H label' δ)
    {x y : V} (hxy : y ∈ rootRow label x ∆ rootRow label' x) :
    δ ≤ |normalizedPairDegree G x y - normalizedPairDegree H x y| := by
  rcases Finset.mem_symmDiff.mp hxy with ⟨hxy, hxy'⟩ | ⟨hxy', hxy⟩
  · have hne := ((mem_rootRow label x y).mp hxy).1
    rw [hG.1 x y hxy, zero_sub, abs_neg, abs_of_nonneg (normalizedPairDegree_nonneg H x y)]
    exact hH.2 x y hne hxy'
  · have hne := ((mem_rootRow label' x y).mp hxy').1
    rw [hH.1 x y hxy', sub_zero, abs_of_nonneg (normalizedPairDegree_nonneg G x y)]
    exact hG.2 x y hne hxy

theorem gap_mul_rootDisagreement_le (G H : KGraph k V)
    (label : V → Option I) (label' : V → Option J) {δ : ℝ}
    (hG : HasPairDegreeGap G label δ) (hH : HasPairDegreeGap H label' δ) :
    δ * rootDisagreement label label' ≤
      ∑ p : V × V, |normalizedPairDegree G p.1 p.2 - normalizedPairDegree H p.1 p.2| := by
  have hrow (x : V) :
      δ * ((rootRow label x ∆ rootRow label' x).card : ℝ) ≤
        ∑ y : V, |normalizedPairDegree G x y - normalizedPairDegree H x y| := by
    calc
      _ = ∑ _y ∈ rootRow label x ∆ rootRow label' x, δ := by simp [mul_comm]
      _ ≤ ∑ y ∈ rootRow label x ∆ rootRow label' x,
          |normalizedPairDegree G x y - normalizedPairDegree H x y| :=
        Finset.sum_le_sum (fun _ hy => gap_le_pairDegree_difference G H label label' hG hH hy)
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun _ _ _ => abs_nonneg _)
  simpa only [rootDisagreement, Nat.cast_sum, Finset.mul_sum, Fintype.sum_prod_type]
    using Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset V)) => hrow x)

/-- Exact finite recovery bound for data-region disagreement, in unnormalized
form.  No equivalence of homomorphism and edit topologies is assumed. -/
theorem gap_mul_dataRegion_disagreement_le (G H : KGraph k V)
    (label : V → Option I) (label' : V → Option J) (m : ℕ) {δ : ℝ}
    (hδ : 0 ≤ δ) (hk : 2 ≤ k)
    (hG : HasPairDegreeGap G label δ) (hH : HasPairDegreeGap H label' δ)
    (hroot : ∀ x, x ∉ dataRegion label → m ≤ (rootRow label x).card)
    (hroot' : ∀ x, x ∉ dataRegion label' → m ≤ (rootRow label' x).card)
    [Nonempty V] :
    δ * m * (dataRegion label ∆ dataRegion label').card ≤
      (Fintype.card V : ℝ) ^ 2 * labeledEditDistance G H := by
  have hcount : (m : ℝ) * (dataRegion label ∆ dataRegion label').card ≤
      rootDisagreement label label' := by
    exact_mod_cast dataRegion_card_le_rootDisagreement label label' m hroot hroot'
  have hmean := mean_abs_normalizedPairDegree_sub_le G H hk
  have hN : 0 < (Fintype.card V : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr Fintype.card_pos) 2
  have hsum := (div_le_iff₀ hN).mp hmean
  calc
    _ = δ * ((m : ℝ) * (dataRegion label ∆ dataRegion label').card) := by ring
    _ ≤ δ * rootDisagreement label label' := mul_le_mul_of_nonneg_left hcount hδ
    _ ≤ _ := (gap_mul_rootDisagreement_le G H label label' hG hH).trans
      (by simpa only [mul_comm] using hsum)

/-- After division by the ambient order, the coefficient is
`N / (δ*m)`, tending to `1 / (δ*w)` when root sizes are `(w+o(1))*N`. -/
theorem dataRegion_fraction_le_labeledEditDistance (G H : KGraph k V)
    (label : V → Option I) (label' : V → Option J) (m : ℕ) {δ : ℝ}
    (hδ : 0 < δ) (hm : 0 < m) (hk : 2 ≤ k)
    (hG : HasPairDegreeGap G label δ) (hH : HasPairDegreeGap H label' δ)
    (hroot : ∀ x, x ∉ dataRegion label → m ≤ (rootRow label x).card)
    (hroot' : ∀ x, x ∉ dataRegion label' → m ≤ (rootRow label' x).card)
    [Nonempty V] :
    ((dataRegion label ∆ dataRegion label').card : ℝ) / Fintype.card V ≤
      (Fintype.card V : ℝ) / (δ * m) * labeledEditDistance G H := by
  have h := gap_mul_dataRegion_disagreement_le G H label label' m hδ.le hk hG hH hroot hroot'
  have hN : 0 < (Fintype.card V : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hM : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have hA : ((dataRegion label ∆ dataRegion label').card : ℝ) ≤
      ((Fintype.card V : ℝ) ^ 2 * labeledEditDistance G H) / (δ * m) := by
    apply (le_div_iff₀ (mul_pos hδ hM)).mpr
    nlinarith only [h]
  calc
    _ ≤ (((Fintype.card V : ℝ) ^ 2 * labeledEditDistance G H) / (δ * m)) /
        Fintype.card V := div_le_div_of_nonneg_right hA hN.le
    _ = _ := by
      field_simp

end SingletonTransfer.KGraph
