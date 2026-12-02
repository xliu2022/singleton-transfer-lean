module

public import SingletonTransfer.Palette.Induced
public import Mathlib.Data.Nat.Find
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Tactic.Ring

/-!
# Optimal weights of minimum support

Merging two uncovered positive colors gives two endpoint weights. On a rainbow
palette the original polynomial value is their weighted average. Optimality
therefore preserves the value at an endpoint, contradicting minimum support.
Covering tuples are required to lie entirely in the positive support.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u
variable {k : ℕ} {V : Type u}

/-- Every distinct pair of colors of `s` occurs in an allowed tuple contained
entirely in `s`. -/
def PairCoveredOn (P : Palette k V) (s : Finset V) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x ≠ y →
    ∃ t ∈ P.tuples, (∀ i, t i ∈ s) ∧ (∃ i, t i = x) ∧ ∃ j, t j = y

/-- Move all mass of `y` to `x`. The ambient color set is unchanged. -/
noncomputable def mergeWeight (w : V → ℝ) (x y : V) : V → ℝ := by
  classical
  exact fun z => if z = x then w x + w y else if z = y then 0 else w z

@[simp] theorem mergeWeight_left (w : V → ℝ) (x y : V) :
    mergeWeight w x y x = w x + w y := by
  classical
  simp [mergeWeight]

theorem mergeWeight_right (w : V → ℝ) {x y : V} (hxy : x ≠ y) :
    mergeWeight w x y y = 0 := by
  classical
  simp [mergeWeight, Ne.symm hxy]

theorem mergeWeight_other (w : V → ℝ) {x y z : V} (hx : z ≠ x) (hy : z ≠ y) :
    mergeWeight w x y z = w z := by
  classical
  simp [mergeWeight, hx, hy]

private theorem mergeWeight_eq_add_sub [DecidableEq V] (w : V → ℝ) {x y : V}
    (hxy : x ≠ y) (z : V) :
    mergeWeight w x y z = w z + (if z = x then w y else 0) -
      (if z = y then w y else 0) := by
  classical
  by_cases hx : z = x
  · subst z
    simp [mergeWeight, hxy]
  · by_cases hy : z = y
    · subst z
      simp [mergeWeight, Ne.symm hxy]
    · simp [mergeWeight, hx, hy]

private theorem tuple_merge_identity_of_left (w : V → ℝ) {x y : V}
    (hxy : x ≠ y) (t : Fin k → V) (ht : Function.Injective t)
    (hx : ∃ i, t i = x) (hy : ¬ ∃ i, t i = y) :
    (w x + w y) * (∏ i, w (t i)) =
      w x * (∏ i, mergeWeight w x y (t i)) +
        w y * (∏ i, mergeWeight w y x (t i)) := by
  classical
  obtain ⟨i, hi⟩ := hx
  have hbase : (∏ j, w (t j)) = w x * ∏ j : {a : Fin k // a ≠ i}, w (t j) := by
    simpa only [hi] using Fintype.prod_eq_mul_prod_subtype_ne (fun a => w (t a)) i
  have hleft : (∏ j, mergeWeight w x y (t j)) =
      (w x + w y) * ∏ j : {a : Fin k // a ≠ i}, w (t j) := by
    rw [Fintype.prod_eq_mul_prod_subtype_ne (fun a => mergeWeight w x y (t a)) i]
    simp only [hi, mergeWeight_left]
    congr 1
    apply Finset.prod_congr rfl
    intro j _
    apply mergeWeight_other
    · intro h
      exact j.property (ht (h.trans hi.symm))
    · exact fun h => hy ⟨j.val, h⟩
  have hright : (∏ j, mergeWeight w y x (t j)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simpa only [hi] using mergeWeight_right w (Ne.symm hxy)
  rw [hbase, hleft, hright]
  ring

/-- The two endpoint merge values satisfy an exact affine identity on every
rainbow tuple which does not use both colors. -/
theorem tuple_merge_identity (w : V → ℝ) {x y : V} (hxy : x ≠ y)
    (t : Fin k → V) (ht : Function.Injective t)
    (hxyabs : ¬ ((∃ i, t i = x) ∧ ∃ j, t j = y)) :
    (w x + w y) * (∏ i, w (t i)) =
      w x * (∏ i, mergeWeight w x y (t i)) +
        w y * (∏ i, mergeWeight w y x (t i)) := by
  classical
  by_cases hx : ∃ i, t i = x
  · exact tuple_merge_identity_of_left w hxy t ht hx (fun hy => hxyabs ⟨hx, hy⟩)
  · by_cases hy : ∃ i, t i = y
    · have h := tuple_merge_identity_of_left w (Ne.symm hxy) t ht hy hx
      simpa only [add_comm] using h
    · have hleft : (∏ i, mergeWeight w x y (t i)) = ∏ i, w (t i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact mergeWeight_other w (fun h => hx ⟨i, h⟩) (fun h => hy ⟨i, h⟩)
      have hright : (∏ i, mergeWeight w y x (t i)) = ∏ i, w (t i) := by
        apply Finset.prod_congr rfl
        intro i _
        exact mergeWeight_other w (fun h => hy ⟨i, h⟩) (fun h => hx ⟨i, h⟩)
      rw [hleft, hright]
      ring

section Finite
variable [Fintype V]

/-- The actual finite set of positive-weight colors. -/
noncomputable def weightSupport (w : V → ℝ) : Finset V := by
  classical
  exact Finset.univ.filter (fun x => 0 < w x)

@[simp] theorem mem_weightSupport {w : V → ℝ} {x : V} :
    x ∈ weightSupport w ↔ 0 < w x := by
  classical
  simp [weightSupport]

theorem sum_mergeWeight (w : V → ℝ) {x y : V} (hxy : x ≠ y) :
    ∑ z, mergeWeight w x y z = ∑ z, w z := by
  classical
  simp_rw [mergeWeight_eq_add_sub w hxy]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
  simp

theorem IsProbabilityWeight.mergeWeight {w : V → ℝ} (hw : IsProbabilityWeight w)
    {x y : V} (hxy : x ≠ y) : IsProbabilityWeight (mergeWeight w x y) := by
  classical
  constructor
  · intro z
    by_cases hx : z = x
    · subst z
      simpa only [mergeWeight_left] using add_nonneg (hw.1 x) (hw.1 y)
    · by_cases hy : z = y
      · subst z
        rw [mergeWeight_right w hxy]
      · simpa only [mergeWeight_other w hx hy] using hw.1 z
  · rw [sum_mergeWeight w hxy]
    exact hw.2

theorem weightSupport_mergeWeight_ssubset {w : V → ℝ} {x y : V}
    (hxy : x ≠ y) (hx : 0 < w x) (hy : 0 < w y) :
    weightSupport (mergeWeight w x y) ⊂ weightSupport w := by
  classical
  apply Finset.ssubset_iff_subset_ne.mpr
  constructor
  · intro z hz
    apply mem_weightSupport.mpr
    by_cases hzx : z = x
    · simpa only [hzx] using hx
    · by_cases hzy : z = y
      · subst z
        have h := mem_weightSupport.mp hz
        rw [mergeWeight_right w hxy] at h
        exact (lt_irrefl _ h).elim
      · simpa only [mergeWeight_other w hzx hzy] using mem_weightSupport.mp hz
  · intro heq
    have hy' : y ∈ weightSupport (mergeWeight w x y) :=
      heq.symm ▸ mem_weightSupport.mpr hy
    have h := mem_weightSupport.mp hy'
    rw [mergeWeight_right w hxy] at h
    exact lt_irrefl _ h

omit [Fintype V] in
/-- The affine identity holds on the full palette if no active tuple covers
the chosen pair. Tuples meeting a zero-weight color vanish at both endpoints. -/
theorem weightedValue_merge_identity (P : Palette k V) (hP : P.Rainbow)
    {w : V → ℝ} (hw : ∀ z, 0 ≤ w z) {x y : V} (hxy : x ≠ y)
    (hx : 0 < w x) (hy : 0 < w y)
    (hcover : ¬ ∃ t ∈ P.tuples, (∀ i, 0 < w (t i)) ∧
      (∃ i, t i = x) ∧ ∃ j, t j = y) :
    (w x + w y) * weightedValue P w =
      w x * weightedValue P (mergeWeight w x y) +
        w y * weightedValue P (mergeWeight w y x) := by
  classical
  simp only [weightedValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro t ht
  by_cases hactive : ∀ i, 0 < w (t i)
  · exact tuple_merge_identity w hxy t (hP t ht)
      (fun h => hcover ⟨t, ht, hactive, h⟩)
  · obtain ⟨i, hi⟩ := not_forall.mp hactive
    have hz : w (t i) = 0 := le_antisymm (le_of_not_gt hi) (hw _)
    have hix : t i ≠ x := by
      intro h
      have : w x = 0 := h ▸ hz
      linarith
    have hiy : t i ≠ y := by
      intro h
      have : w y = 0 := h ▸ hz
      linarith
    have hbase : (∏ j, w (t j)) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hz
    have hleft : (∏ j, mergeWeight w x y (t j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) ((mergeWeight_other w hix hiy).trans hz)
    have hright : (∏ j, mergeWeight w y x (t j)) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) ((mergeWeight_other w hiy hix).trans hz)
    simp [hbase, hleft, hright]

/-- Among the maximizing probability weights, one has minimum support size. -/
theorem exists_optimal_min_support [Nonempty V] (P : Palette k V) :
    ∃ w, IsProbabilityWeight w ∧ weightedValue P w = lagrangian P ∧
      ∀ v, IsProbabilityWeight v → weightedValue P v = lagrangian P →
        (weightSupport w).card ≤ (weightSupport v).card := by
  classical
  have hex : ∃ n : ℕ, ∃ w : V → ℝ,
      IsProbabilityWeight w ∧ weightedValue P w = lagrangian P ∧
        (weightSupport w).card = n := by
    obtain ⟨w, hw, he⟩ := exists_weightedValue_eq_lagrangian P
    exact ⟨_, w, hw, he, rfl⟩
  obtain ⟨w, hw, he, hcard⟩ := Nat.find_spec hex
  refine ⟨w, hw, he, ?_⟩
  intro v hv heq
  rw [hcard]
  exact Nat.find_min' hex ⟨v, hv, heq, rfl⟩

/-- A minimum-support optimal weighting of a rainbow palette is pair-covered
on its positive support, using tuples contained in that support. -/
theorem pairCoveredOn_of_minimal_support (P : Palette k V) (hP : P.Rainbow)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (hopt : weightedValue P w = lagrangian P)
    (hmin : ∀ v, IsProbabilityWeight v → weightedValue P v = lagrangian P →
      (weightSupport w).card ≤ (weightSupport v).card) :
    PairCoveredOn P (weightSupport w) := by
  classical
  intro x hx y hy hxy
  have hxpos := mem_weightSupport.mp hx
  have hypos := mem_weightSupport.mp hy
  by_contra hn
  have hcover : ¬ ∃ t ∈ P.tuples, (∀ i, 0 < w (t i)) ∧
      (∃ i, t i = x) ∧ ∃ j, t j = y := by
    simpa only [mem_weightSupport] using hn
  have hident := weightedValue_merge_identity P hP hw.1 hxy hxpos hypos hcover
  have hleft := weightedValue_le_lagrangian P (hw.mergeWeight hxy)
  have hright := weightedValue_le_lagrangian P (hw.mergeWeight (Ne.symm hxy))
  have hleft_eq : weightedValue P (mergeWeight w x y) = lagrangian P := by
    rw [hopt] at hident
    nlinarith
  have hcard := hmin _ (hw.mergeWeight hxy) hleft_eq
  exact (not_lt_of_ge hcard)
    (Finset.card_lt_card (weightSupport_mergeWeight_ssubset hxy hxpos hypos))

/-- Every finite nonempty rainbow palette has a pair-covered positive support
carrying its Lagrangian. -/
theorem exists_optimal_pairCovered_support [Nonempty V] (P : Palette k V) (hP : P.Rainbow) :
    ∃ w, IsProbabilityWeight w ∧ weightedValue P w = lagrangian P ∧
      PairCoveredOn P (weightSupport w) := by
  obtain ⟨w, hw, he, hmin⟩ := exists_optimal_min_support P
  exact ⟨w, hw, he, pairCoveredOn_of_minimal_support P hP hw he hmin⟩

theorem weightSupport_nonempty {w : V → ℝ} (hw : IsProbabilityWeight w) :
    (weightSupport w).Nonempty := by
  classical
  by_contra hs
  have hz (x : V) : w x = 0 :=
    le_antisymm (le_of_not_gt (fun hx => hs ⟨x, mem_weightSupport.mpr hx⟩)) (hw.1 x)
  have hsum := hw.2
  simp [hz] at hsum

/-- Restricting to positive colors retains all of the total mass. -/
theorem sum_weightSupport {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    (∑ x : weightSupport w, w x.val) = ∑ x, w x := by
  classical
  rw [Finset.sum_coe_sort]
  apply Finset.sum_subset (Finset.subset_univ _)
  intro x _ hx
  exact le_antisymm (le_of_not_gt (fun h => hx (mem_weightSupport.mpr h))) (hw x)

/-- The restricted weight is a probability weighting on the actual subtype. -/
theorem IsProbabilityWeight.restrictSupport {w : V → ℝ} (hw : IsProbabilityWeight w) :
    IsProbabilityWeight (fun x : weightSupport w => w x.val) :=
  ⟨fun x => hw.1 x.val, (sum_weightSupport hw.1).trans hw.2⟩

/-- Extending the positive-support weight by zero recovers the original weight. -/
theorem pushWeight_restrictSupport {w : V → ℝ} (hw : ∀ x, 0 ≤ w x) :
    pushWeight Subtype.val (fun x : weightSupport w => w x.val) = w := by
  classical
  funext y
  simp only [pushWeight, Finset.sum_filter]
  rw [Finset.sum_coe_sort (weightSupport w) (fun z : V => if z = y then w z else 0)]
  by_cases hy : y ∈ weightSupport w
  · simp [hy]
  · have hz : w y = 0 :=
      le_antisymm (le_of_not_gt (fun h => hy (mem_weightSupport.mpr h))) (hw y)
    simp [hy, hz]

/-- The induced positive-support palette has exactly the same weighted value. -/
theorem weightedValue_induce_weightSupport (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) :
    weightedValue (P.induce (weightSupport w)) (fun x => w x.val) = weightedValue P w := by
  change weightedValue (P.clone Subtype.val) (fun x : weightSupport w => w x.val) = _
  rw [weightedValue_clone, pushWeight_restrictSupport hw]

/-- The support of an optimal weight preserves the Lagrangian after induction. -/
theorem lagrangian_induce_weightSupport (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) (hopt : weightedValue P w = lagrangian P) :
    lagrangian (P.induce (weightSupport w)) = lagrangian P := by
  apply le_antisymm (induceHom P (weightSupport w)).lagrangian_le
  have h := weightedValue_le_lagrangian (P.induce (weightSupport w)) hw.restrictSupport
  rw [weightedValue_induce_weightSupport P hw.1, hopt] at h
  exact h

omit [Fintype V] in
/-- Coverage within a set becomes ordinary pair coverage on its induced palette. -/
theorem PairCoveredOn.induce {P : Palette k V} {s : Finset V} (hP : PairCoveredOn P s) :
    PairCoveredOn (P.induce s) Finset.univ := by
  intro x _ y _ hxy
  have hval : x.val ≠ y.val := fun h => hxy (Subtype.ext h)
  obtain ⟨t, ht, hts, ⟨i, hi⟩, ⟨j, hj⟩⟩ := hP x.val x.property y.val y.property hval
  let u : Fin k → s := fun a => ⟨t a, hts a⟩
  refine ⟨u, mem_induce.mpr ht, fun _ => Finset.mem_univ _, ?_, ?_⟩
  · exact ⟨i, Subtype.ext hi⟩
  · exact ⟨j, Subtype.ext hj⟩

/-- An actual induced palette with positive optimal weights and pair-covered
colors realizes the original Lagrangian. -/
theorem exists_pairCovered_induced_optimum [Nonempty V] (P : Palette k V) (hP : P.Rainbow) :
    ∃ s : Finset V, s.Nonempty ∧
      ∃ w : s → ℝ, IsProbabilityWeight w ∧ (∀ x, 0 < w x) ∧
        lagrangian (P.induce s) = lagrangian P ∧
        weightedValue (P.induce s) w = lagrangian (P.induce s) ∧
        PairCoveredOn (P.induce s) Finset.univ := by
  obtain ⟨w, hw, hopt, hcover⟩ := exists_optimal_pairCovered_support P hP
  refine ⟨weightSupport w, weightSupport_nonempty hw, (fun x => w x.val),
    hw.restrictSupport, (fun x => mem_weightSupport.mp x.property),
    lagrangian_induce_weightSupport P hw hopt, ?_, hcover.induce⟩
  rw [weightedValue_induce_weightSupport P hw.1, hopt,
    lagrangian_induce_weightSupport P hw hopt]

end Finite
end SingletonTransfer.Palette
