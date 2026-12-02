module

public import SingletonTransfer.Palette.ConditionalSampling

/-!
# The support-sensitive minimum coordinate-degree capacity

Each conditional degree is the actual probability of an allowed tuple
with one coordinate prescribed. A lower degree bound is imposed only on
colors of positive weight. Multiplying its inequalities by that weight
gives a closed feasible set, including limits in which colors disappear
from the support. Compactness therefore proves that the maximum degree
bound is attained; no continuity of the support-sensitive minimum is
assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u

variable {k : ℕ} {V : Type u}

attribute [local instance] Classical.propDecidable

/-- A conditional degree is a finite polynomial in the color weights. -/
theorem continuous_conditionalDegree (P : Palette k V) (s : Fin k) (x : V) :
    Continuous (fun w => conditionalDegree P w s x) := by
  unfold conditionalDegree
  apply continuous_finsetSum
  intro t _
  by_cases ht : t s = x
  · simp only [ht, ↓reduceIte]
    exact continuous_finsetProd _ (fun i _ => continuous_apply (t i))
  · simp only [ht, ↓reduceIte]
    exact continuous_const

/-- The lower bound concerns every position and every positive color. -/
def CoordinateDegreeAtLeast (P : Palette k V) (w : V → ℝ) (d : ℝ) : Prop :=
  ∀ (s : Fin k) (x : V), 0 < w x → d ≤ conditionalDegree P w s x

theorem CoordinateDegreeAtLeast.mono {P : Palette k V} {w : V → ℝ}
    {d e : ℝ} (h : P.CoordinateDegreeAtLeast w d) (hed : e ≤ d) :
    P.CoordinateDegreeAtLeast w e := fun s x hx => hed.trans (h s x hx)

theorem coordinateDegreeAtLeast_zero (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) : P.CoordinateDegreeAtLeast w 0 :=
  fun s x _ => conditionalDegree_nonneg P hw s x

/-- The support condition has a polynomial formulation on nonnegative
weights, so zero-weight colors impose no constraint. -/
theorem coordinateDegreeAtLeast_iff_mul (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (d : ℝ) :
    P.CoordinateDegreeAtLeast w d ↔
      ∀ (s : Fin k) (x : V), w x * (d - conditionalDegree P w s x) ≤ 0 := by
  constructor
  · intro h s x
    by_cases hx : 0 < w x
    · exact mul_nonpos_of_nonneg_of_nonpos (hw x) (sub_nonpos.mpr (h s x hx))
    · have hx0 : w x = 0 := (le_of_not_gt hx).antisymm (hw x)
      simp only [hx0, zero_mul, le_refl]
  · intro h s x hx
    have h' : w x * (d - conditionalDegree P w s x) ≤ w x * 0 := by
      simpa only [mul_zero] using h s x
    have h' := (mul_le_mul_iff_of_pos_left hx).mp h'
    exact sub_nonpos.mp h'

variable [Fintype V]

/-- Conditional probabilities are bounded by one without a rainbow
assumption; repeated colors in allowed tuples are permitted. -/
theorem conditionalDegree_le_one_of_probabilityWeight (P : Palette k V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) (s : Fin k) (x : V) :
    conditionalDegree P w s x ≤ 1 := by
  rw [← fixedSuccess_tuples_eq_conditionalDegree]
  have hf := isProbabilityWeight_fixedWeight hw s x
  calc
    fixedSuccess w P.tuples s x ≤ ∑ t, fixedWeight w s x t :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
        (fun t _ _ => hf.1 t)
    _ = 1 := hf.2

/-- A genuine minimum degree lower bound cannot exceed the palette's
ordinary weighted tuple probability. -/
theorem CoordinateDegreeAtLeast.le_weightedValue (P : Palette k V) (hk : 0 < k)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : P.CoordinateDegreeAtLeast w d) : d ≤ P.weightedValue w := by
  have htotal (x : V) (hx : 0 < w x) : (k : ℝ) * (1 - (1 - d)) ≤ totalDegree P w x := by
    calc
      _ = ∑ _s : Fin k, d := by simp
      _ ≤ totalDegree P w x := Finset.sum_le_sum fun s _ => hd s x hx
  have h := weightedValue_ge_of_totalDegree P hk hw htotal
  simpa only [sub_sub_cancel] using h

/-- The closed, bounded set of admissible weight/degree pairs. -/
def coordinateDegreeFeasible (P : Palette k V) : Set ((V → ℝ) × ℝ) :=
  {z | IsProbabilityWeight z.1 ∧ z.2 ∈ Set.Icc 0 1 ∧
    ∀ (s : Fin k) (x : V),
      z.1 x * (z.2 - conditionalDegree P z.1 s x) ≤ 0}

theorem mem_coordinateDegreeFeasible_iff (P : Palette k V) (w : V → ℝ) (d : ℝ) :
    (w, d) ∈ coordinateDegreeFeasible P ↔
      IsProbabilityWeight w ∧ d ∈ Set.Icc 0 1 ∧ P.CoordinateDegreeAtLeast w d := by
  constructor
  · rintro ⟨hw, hd, hmul⟩
    exact ⟨hw, hd, (coordinateDegreeAtLeast_iff_mul P hw.1 d).mpr hmul⟩
  · rintro ⟨hw, hd, hdeg⟩
    exact ⟨hw, hd, (coordinateDegreeAtLeast_iff_mul P hw.1 d).mp hdeg⟩

theorem isClosed_coordinateDegreeFeasible (P : Palette k V) :
    IsClosed (coordinateDegreeFeasible P) := by
  unfold coordinateDegreeFeasible
  simp only [Set.ofPred_and, Set.ofPred_forall]
  apply IsClosed.inter (isClosed_probabilityWeights.preimage continuous_fst)
  apply IsClosed.inter (isClosed_Icc.preimage continuous_snd)
  apply isClosed_iInter
  intro s
  apply isClosed_iInter
  intro x
  exact isClosed_le
    (((continuous_apply x).comp continuous_fst).mul
      (continuous_snd.sub ((continuous_conditionalDegree P s x).comp continuous_fst)))
    continuous_const

theorem isCompact_coordinateDegreeFeasible (P : Palette k V) :
    IsCompact (coordinateDegreeFeasible P) := by
  apply IsCompact.of_isClosed_subset
    (isCompact_probabilityWeights.prod (isCompact_Icc : IsCompact (Set.Icc (0 : ℝ) 1)))
    (isClosed_coordinateDegreeFeasible P)
  intro z hz
  exact ⟨hz.1, hz.2.1⟩

/-- The maximum supported coordinate-degree bound. Zero is included so
the capacity of a palette on an empty color type is exactly zero. -/
def coordinateDegreeCapacity (P : Palette k V) : ℝ :=
  sSup (insert 0 (Prod.snd '' coordinateDegreeFeasible P))

theorem coordinateDegreeCapacity_bddAbove (P : Palette k V) :
    BddAbove (insert 0 (Prod.snd '' coordinateDegreeFeasible P)) := by
  refine ⟨1, ?_⟩
  intro z hz
  rcases hz with rfl | ⟨p, hp, rfl⟩
  · exact zero_le_one
  · exact hp.2.1.2

theorem coordinateDegreeCapacity_nonneg (P : Palette k V) :
    0 ≤ coordinateDegreeCapacity P :=
  le_csSup (coordinateDegreeCapacity_bddAbove P) (Set.mem_insert 0 _)

theorem coordinateDegreeCapacity_le (P : Palette k V) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ z ∈ coordinateDegreeFeasible P, z.2 ≤ b) :
    coordinateDegreeCapacity P ≤ b := by
  apply csSup_le (Set.insert_nonempty 0 _)
  intro z hz
  rcases hz with rfl | ⟨p, hp, rfl⟩
  · exact hb
  · exact h p hp

theorem coordinateDegreeCapacity_le_one (P : Palette k V) :
    coordinateDegreeCapacity P ≤ 1 :=
  coordinateDegreeCapacity_le P zero_le_one (fun _ hz => hz.2.1.2)

theorem CoordinateDegreeAtLeast.le_capacity (P : Palette k V)
    {w : V → ℝ} (hw : IsProbabilityWeight w) {d : ℝ}
    (hd : d ∈ Set.Icc 0 1) (h : P.CoordinateDegreeAtLeast w d) :
    d ≤ coordinateDegreeCapacity P := by
  apply le_csSup (coordinateDegreeCapacity_bddAbove P)
  exact Set.mem_insert_of_mem 0
    ⟨(w, d), (mem_coordinateDegreeFeasible_iff P w d).mpr ⟨hw, hd, h⟩, rfl⟩

/-- The supported minimum degree has an actual maximizing probability
weight, including boundary weights with zero coordinates. -/
theorem exists_coordinateDegreeAtLeast_capacity [Nonempty V] (P : Palette k V) :
    ∃ w, IsProbabilityWeight w ∧
      P.CoordinateDegreeAtLeast w (coordinateDegreeCapacity P) := by
  have hnonempty : (coordinateDegreeFeasible P).Nonempty := by
    obtain ⟨w, hw⟩ := exists_probabilityWeight (V := V)
    exact ⟨(w, 0), (mem_coordinateDegreeFeasible_iff P w 0).mpr
      ⟨hw, ⟨le_rfl, zero_le_one⟩, coordinateDegreeAtLeast_zero P hw.1⟩⟩
  obtain ⟨z, hz, hmax⟩ := (isCompact_coordinateDegreeFeasible P).exists_isMaxOn
    hnonempty continuous_snd.continuousOn
  have hz' := (mem_coordinateDegreeFeasible_iff P z.1 z.2).mp hz
  have heq : coordinateDegreeCapacity P = z.2 := by
    apply le_antisymm
    · exact coordinateDegreeCapacity_le P hz'.2.1.1 hmax
    · exact CoordinateDegreeAtLeast.le_capacity P hz'.1 hz'.2.1 hz'.2.2
  exact ⟨z.1, hz'.1, heq ▸ hz'.2.2⟩

/-- The coordinate-degree objective is bounded by the ordinary palette
Lagrangian, since averaging its bounds recovers the tuple probability. -/
theorem coordinateDegreeCapacity_le_lagrangian (P : Palette k V) (hk : 0 < k) :
    coordinateDegreeCapacity P ≤ lagrangian P := by
  apply coordinateDegreeCapacity_le P (lagrangian_nonneg P)
  intro z hz
  have h := (mem_coordinateDegreeFeasible_iff P z.1 z.2).mp hz
  exact (CoordinateDegreeAtLeast.le_weightedValue P hk h.1 h.2.2).trans
    (weightedValue_le_lagrangian P h.1)

end SingletonTransfer.Palette
