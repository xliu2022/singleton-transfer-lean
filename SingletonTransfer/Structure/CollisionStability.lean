module

public import SingletonTransfer.Structure.Collision
public import Mathlib.Analysis.Real.Sqrt

/-!
# All three near-equality conclusions of the collision lemma

The graph orders, data sets, root sets, and weight vectors may all vary.
The root sets are arbitrary admissible choices.  The last conclusion uses
an actual finite maximum with the value zero on the empty data set.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators Topology
open Filter

theorem tendsto_zero_of_square {ι : Type*} {l : Filter ι} {f : ι → ℝ}
    (h : Tendsto (fun i => (f i)^2) l (𝓝 0)) : Tendsto f l (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [Real.norm_eq_abs, Real.sqrt_sq_eq_abs, Real.sqrt_zero] using h.sqrt

/-- A positive limiting coefficient cannot hide a nonnegative error. -/
theorem tendsto_zero_of_nonneg_mul_le {ι : Type*} {l : Filter ι}
    {c u ε : ι → ℝ} {b : ℝ} (hu : ∀ i, 0 ≤ u i)
    (hc : Tendsto c l (𝓝 b)) (hb : 0 < b) (hε : Tendsto ε l (𝓝 0))
    (hbound : ∀ i, c i * u i ≤ ε i) : Tendsto u l (𝓝 0) := by
  have hevent : ∀ᶠ i in l, b / 2 < c i :=
    hc.eventually (eventually_gt_nhds (by linarith : b / 2 < b))
  apply squeeze_zero' (Eventually.of_forall hu) _
    (show Tendsto (fun i => ε i / (b / 2)) l (𝓝 0) by simpa using hε.div_const (b / 2))
  filter_upwards [hevent] with i hi
  apply (le_div_iff₀ (half_pos hb)).mpr
  have hm := mul_le_mul_of_nonneg_right hi.le (hu i)
  nlinarith only [hm, hbound i]

namespace Palette

variable {V : Type*} [Fintype V] {q : ℕ}

theorem selectedRootMass_mem_unitInterval {w : V ⊕ Fin q → ℝ}
    (hw : IsProbabilityWeight w) : selectedRootMass w ∈ Set.Icc (0 : ℝ) 1 := by
  have hd : 0 ≤ ∑ v : V, w (Sum.inl v) := Finset.sum_nonneg fun v _ => hw.1 _
  have ht := hw.2
  rw [Fintype.sum_sum_type] at ht
  refine ⟨Finset.sum_nonneg (fun _r _ => hw.1 _), ?_⟩
  dsimp [selectedRootMass]
  linarith

theorem selectedRootVariance_nonneg (w : V ⊕ Fin q → ℝ) : 0 ≤ selectedRootVariance w :=
  Finset.sum_nonneg fun _r _ => sq_nonneg _

/-- The maximum includes zero so that an empty data set causes no exception. -/
def maxDataWeight (w : V → ℝ) : ℝ :=
  (insert 0 (Finset.univ.image w)).max' (by simp)

theorem maxDataWeight_sq_le_sum (w : V → ℝ) : (maxDataWeight w)^2 ≤ ∑ v, (w v)^2 := by
  have hm := Finset.max'_mem (insert 0 (Finset.univ.image w)) (by simp)
  change maxDataWeight w ∈ insert 0 (Finset.univ.image w) at hm
  rcases Finset.mem_insert.mp hm with hm | hm
  · rw [hm]
    simpa using Finset.sum_nonneg (fun v (_ : v ∈ Finset.univ) => sq_nonneg (w v))
  · obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hm
    rw [← hv]
    exact Finset.single_le_sum (fun u _ => sq_nonneg (w u)) (Finset.mem_univ v)

@[simp] theorem maxDataWeight_of_isEmpty [IsEmpty V] (w : V → ℝ) : maxDataWeight w = 0 := by
  simp [maxDataWeight]

theorem selectedRootMass_rootPartition [DecidableEq V] (R : Finset V) (e : R ↪ Fin q)
    (w : V → ℝ) : selectedRootMass (pushWeight (rootPartitionMap R e) w) = ∑ v ∈ R, w v := by
  classical
  simp only [selectedRootMass, pushWeight, Finset.sum_filter]
  rw [Finset.sum_comm]
  calc
    _ = ∑ x : V, if x ∈ R then w x else 0 := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : x ∈ R <;> simp [rootPartitionMap, hx]
    _ = _ := by
      rw [← Finset.sum_filter]
      congr 1
      ext x
      simp

/-- Every admissible choice of roots has the three limits asserted in Lemma 2.4. -/
theorem rootPartition_near_extremal_convergence
    {n q : ℕ} (hq : n + 3 ≤ q) (hthreshold : (n + 1) * (n + 2) < q)
    {a center : ℝ} (ha : a ≤ 1) (hcenter : center ∈ Set.Ioo (0 : ℝ) 1)
    (hzero : phiObjectiveSlope q (n + 3) a center = 0)
    {U : ℕ → Type*} [∀ j, Fintype (U j)] [∀ j, DecidableEq (U j)]
    (P : ∀ j, Palette (n + 3) (U j)) (hP : ∀ j, (P j).Rainbow)
    (R : ∀ j, Finset (U j)) (hR : ∀ j, (R j).card ≤ q)
    (w : ∀ j, U j → ℝ) (hw : ∀ j, IsProbabilityWeight (w j))
    (hdata : ∀ j, lagrangian ((P j).induce (R j)ᶜ) ≤ a)
    (hnear : Tendsto (fun j => weightedValue (P j) (w j)) atTop (𝓝 (phi q (n + 3) a))) :
    let z := fun j => pushWeight (rootPartitionMap (R j) (rootLabel (R j) (hR j))) (w j)
    Tendsto (fun j => selectedRootMass (z j)) atTop (𝓝 center) ∧
      (∀ r : Fin q, Tendsto (fun j => z j (Sum.inr r)) atTop (𝓝 (center / (q : ℝ)))) ∧
      Tendsto (fun j => maxDataWeight (fun v : ((R j)ᶜ : Finset (U j)) => w j v))
        atTop (𝓝 0) := by
  let z := fun j => pushWeight (rootPartitionMap (R j) (rootLabel (R j) (hR j))) (w j)
  let s := fun j => selectedRootMass (z j)
  let v := fun j => selectedRootVariance (z j)
  let d := fun j => ∑ x : ((R j)ᶜ : Finset (U j)), (w j x)^2
  let gap := fun j => phi q (n + 3) a - weightedValue (P j) (w j)
  have hz (j : ℕ) : IsProbabilityWeight (z j) :=
    (hw j).pushWeight (rootPartitionMap (R j) (rootLabel (R j) (hR j)))
  have hs (j : ℕ) : s j ∈ Set.Icc (0 : ℝ) 1 := selectedRootMass_mem_unitInterval (hz j)
  have hv (j : ℕ) : 0 ≤ v j := selectedRootVariance_nonneg (z j)
  have hd (j : ℕ) : 0 ≤ d j := Finset.sum_nonneg fun x _ => sq_nonneg _
  have hgap : Tendsto gap atTop (𝓝 0) := by
    simpa only [gap, sub_self] using hnear.const_sub (phi q (n + 3) a)
  have hj (j : ℕ) :
      phi q (n + 3) a - phiObjective q (n + 3) a (s j) +
        ((n + 3).choose 2 : ℝ) * (1-s j)^(n+1) * v j +
        ((n+3 : ℕ) : ℝ) * s j * (1-s j)^n * d j ≤ gap j :=
    rootPartition_joint_collision_deficit (P j) (hP j) (R j) (hR j)
      (by omega) (hw j) (hdata j)
  have hfirst (j : ℕ) : 0 ≤ phi q (n + 3) a - phiObjective q (n + 3) a (s j) :=
    sub_nonneg.mpr (phiObjective_le_phi q (n + 3) a (hs j))
  have hr (j : ℕ) : 0 ≤ ((n + 3).choose 2 : ℝ) * (1-s j)^(n+1) * v j :=
    mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (sub_nonneg.mpr (hs j).2) _)) (hv j)
  have hdat (j : ℕ) : 0 ≤ ((n+3 : ℕ) : ℝ) * s j * (1-s j)^n * d j :=
    mul_nonneg (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hs j).1)
      (pow_nonneg (sub_nonneg.mpr (hs j).2) _)) (hd j)
  have hmasssq : Tendsto (fun j => (s j - center)^2) atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_mul_le (fun j => sq_nonneg _) tendsto_const_nhds
      (half_pos (rootStrongConcavityConstant_pos q (n+1) (by omega)
        (by simpa only [Nat.add_assoc] using hthreshold))) hgap
    intro j
    have hqgap := phi_quadratic_gap q (n+1) (by omega)
      (by simpa only [Nat.add_assoc] using hthreshold) ha
      ⟨hcenter.1.le, hcenter.2.le⟩ hzero (hs j)
    nlinarith only [hqgap, hj j, hr j, hdat j]
  have hmass : Tendsto s atTop (𝓝 center) := by
    have ht := (tendsto_zero_of_square hmasssq).add_const center
    simpa only [sub_add_cancel, zero_add] using ht
  have hchoose : (0 : ℝ) < (n + 3).choose 2 := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n + 3)
  have hvar : Tendsto v atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_mul_le hv
      (((tendsto_const_nhds.sub hmass).pow (n+1)).const_mul ((n + 3).choose 2 : ℝ))
      (mul_pos hchoose (pow_pos (sub_pos.mpr hcenter.2) _)) hgap
    intro j
    linarith only [hj j, hfirst j, hdat j]
  have hdata0 : Tendsto d atTop (𝓝 0) := by
    apply tendsto_zero_of_nonneg_mul_le hd
      ((hmass.const_mul ((n+3 : ℕ) : ℝ)).mul ((tendsto_const_nhds.sub hmass).pow n))
      (mul_pos (mul_pos (by positivity) hcenter.1) (pow_pos (sub_pos.mpr hcenter.2) _)) hgap
    intro j
    linarith only [hj j, hfirst j, hr j]
  refine ⟨hmass, ?_, ?_⟩
  · intro r
    have hsq : Tendsto (fun j => (z j (Sum.inr r) - s j / (q : ℝ))^2) atTop (𝓝 0) :=
      squeeze_zero (fun j => sq_nonneg _) (fun j =>
        Finset.single_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin q))) =>
          sq_nonneg (z j (Sum.inr i) - s j / (q : ℝ))) (Finset.mem_univ r)) hvar
    have ht := (tendsto_zero_of_square hsq).add (hmass.div_const (q : ℝ))
    simpa only [sub_add_cancel, zero_add] using ht
  · apply tendsto_zero_of_square
    exact squeeze_zero (fun j => sq_nonneg _) (fun j => maxDataWeight_sq_le_sum _) hdata0

end Palette
end SingletonTransfer
