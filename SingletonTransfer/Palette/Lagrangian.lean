module

public import SingletonTransfer.Palette.Weight
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Topology.Order.Compact
public import Mathlib.Tactic.FieldSimp

/-!
# Palette Lagrangians

The palette polynomial attains its maximum on the probability simplex. The
supremum definition includes zero so that the empty color set has value zero.
-/

@[expose] public section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v
variable {k : ℕ} {V : Type u} {W : Type v}

/-- The palette polynomial is continuous in all vertex weights. -/
theorem continuous_weightedValue (P : Palette k V) : Continuous (weightedValue P) := by
  apply continuous_finsetSum
  intro t _
  exact continuous_finsetProd _ (fun i _ => continuous_apply (t i))

variable [Fintype V]

/-- The simplex is a closed subset of the unit cube. -/
theorem isClosed_probabilityWeights : IsClosed {w : V → ℝ | IsProbabilityWeight w} := by
  have heq : {w : V → ℝ | IsProbabilityWeight w} =
      (⋂ v : V, {w : V → ℝ | 0 ≤ w v}) ∩ {w : V → ℝ | ∑ v, w v = 1} := by
    ext w
    simp [IsProbabilityWeight]
  rw [heq]
  apply IsClosed.inter
  · exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_apply v)
  · exact isClosed_eq (continuous_finsetSum _ (fun v _ => continuous_apply v))
      continuous_const

theorem isCompact_probabilityWeights : IsCompact {w : V → ℝ | IsProbabilityWeight w} := by
  apply IsCompact.of_isClosed_subset
    (isCompact_Icc : IsCompact (Set.Icc (0 : V → ℝ) 1)) isClosed_probabilityWeights
  intro w hw
  exact ⟨hw.1, fun v => hw.le_one v⟩

/-- The maximum probability of an allowed tuple. Zero is included to cover an
empty color set, on which no probability weight exists. -/
noncomputable def lagrangian (P : Palette k V) : ℝ :=
  sSup (insert 0 (weightedValue P '' {w : V → ℝ | IsProbabilityWeight w}))

theorem lagrangian_bddAbove (P : Palette k V) :
    BddAbove (insert 0 (weightedValue P '' {w : V → ℝ | IsProbabilityWeight w})) := by
  refine ⟨1, ?_⟩
  intro x hx
  rcases hx with rfl | ⟨w, hw, rfl⟩
  · exact zero_le_one
  · exact weightedValue_le_one P hw

theorem lagrangian_nonneg (P : Palette k V) : 0 ≤ lagrangian P := by
  exact le_csSup (lagrangian_bddAbove P) (Set.mem_insert 0 _)

theorem weightedValue_le_lagrangian (P : Palette k V) {w : V → ℝ}
    (hw : IsProbabilityWeight w) : weightedValue P w ≤ lagrangian P := by
  exact le_csSup (lagrangian_bddAbove P) (Set.mem_insert_of_mem 0 ⟨w, hw, rfl⟩)

/-- To bound the Lagrangian, it suffices to bound every probability weighting. -/
theorem lagrangian_le (P : Palette k V) {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ w, IsProbabilityWeight w → weightedValue P w ≤ a) : lagrangian P ≤ a := by
  apply csSup_le (Set.insert_nonempty 0 _)
  intro x hx
  rcases hx with rfl | ⟨w, hw, rfl⟩
  · exact ha
  · exact h w hw

theorem lagrangian_le_one (P : Palette k V) : lagrangian P ≤ 1 :=
  lagrangian_le P zero_le_one (fun _ hw => weightedValue_le_one P hw)

@[simp] theorem lagrangian_empty : lagrangian (empty k V) = 0 := by
  apply le_antisymm _ (lagrangian_nonneg _)
  exact lagrangian_le _ le_rfl (fun _ _ => by simp)

@[simp] theorem lagrangian_of_isEmpty [IsEmpty V] (P : Palette k V) :
    lagrangian P = 0 := by
  apply le_antisymm _ (lagrangian_nonneg _)
  apply lagrangian_le _ le_rfl
  intro w hw
  have h := hw.2
  simp at h

/-- A maximizing probability weighting exists whenever there is at least one
color. -/
theorem exists_weightedValue_eq_lagrangian [Nonempty V] (P : Palette k V) :
    ∃ w, IsProbabilityWeight w ∧ weightedValue P w = lagrangian P := by
  obtain ⟨w, hw, hmax⟩ := isCompact_probabilityWeights.exists_isMaxOn
    exists_probabilityWeight (continuous_weightedValue P).continuousOn
  refine ⟨w, hw, le_antisymm (weightedValue_le_lagrangian P hw) ?_⟩
  exact lagrangian_le P (weightedValue_nonneg P hw.1) hmax

@[simp] theorem lagrangian_complete [Nonempty V] : lagrangian (complete k V) = 1 := by
  obtain ⟨w, hw⟩ := exists_probabilityWeight (V := V)
  apply le_antisymm (lagrangian_le_one _)
  simpa [weightedValue_complete_eq_one hw] using
    weightedValue_le_lagrangian (complete k V) hw

/-- Normalizing arbitrary nonnegative weights gives the sharp bound in terms of
 their total mass. Positive arity also covers the zero-mass case. -/
theorem weightedValue_le_lagrangian_mul_mass_pow (P : Palette k V) (hk : 0 < k)
    {w : V → ℝ} (hw : ∀ v, 0 ≤ w v) :
    weightedValue P w ≤ lagrangian P * (∑ v, w v) ^ k := by
  let t : ℝ := ∑ v, w v
  have ht0 : 0 ≤ t := Finset.sum_nonneg fun v _ => hw v
  by_cases ht : t = 0
  · calc
      weightedValue P w ≤ t ^ k := weightedValue_le_mass_pow P hw
      _ = lagrangian P * t ^ k := by simp [ht, Nat.ne_of_gt hk]
  · have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht)
    let u : V → ℝ := fun v => w v / t
    have hu : IsProbabilityWeight u := by
      constructor
      · intro v
        exact div_nonneg (hw v) ht0
      · change (∑ v, w v / t) = 1
        simp_rw [div_eq_mul_inv]
        rw [← Finset.sum_mul]
        exact mul_inv_cancel₀ ht
    have hscale : weightedValue P w = t ^ k * weightedValue P u := by
      rw [← weightedValue_smul]
      congr 1
      funext v
      dsimp [u]
      exact (mul_div_cancel₀ (w v) ht).symm
    rw [hscale, mul_comm (lagrangian P)]
    exact mul_le_mul_of_nonneg_left (weightedValue_le_lagrangian P hu) (pow_nonneg ht0 _)

section Hom
variable [Fintype W]

/-- Pushing a probability weight through a homomorphism proves monotonicity. -/
theorem Hom.lagrangian_le {P : Palette k V} {Q : Palette k W} (f : Hom P Q) :
    lagrangian P ≤ lagrangian Q := by
  apply SingletonTransfer.Palette.lagrangian_le P (lagrangian_nonneg Q)
  intro w hw
  exact (f.weightedValue_le hw.1).trans (weightedValue_le_lagrangian Q (hw.pushWeight f))

theorem lagrangian_eq_of_homs {P : Palette k V} {Q : Palette k W}
    (f : Hom P Q) (g : Hom Q P) : lagrangian P = lagrangian Q :=
  le_antisymm f.lagrangian_le g.lagrangian_le

/-- Bijective changes of color names preserve the Lagrangian. -/
theorem lagrangian_image_equiv [DecidableEq W] (P : Palette k V) (e : V ≃ W) :
    lagrangian (P.image e) = lagrangian P := by
  let back : Hom (P.image e) P :=
    { toFun := e.symm
      map_tuple := by
        intro t ht
        obtain ⟨s, hs, rfl⟩ := mem_image.mp ht
        simpa [Function.comp_def] using hs }
  exact lagrangian_eq_of_homs back (P.toImage e)

end Hom

end SingletonTransfer.Palette
