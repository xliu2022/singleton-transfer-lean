module

public import SingletonTransfer.Transforms.TernaryMassUniqueness

/-!
# The finite numerical conditions for extending repaired root labels

Every condition is strict at the actual balanced optimum. They control
internal data degree, root-to-data links, cross-root nonneighbors, the
exclusion of two root blocks, and pinning a color missing one root block.
-/

@[expose] public section

namespace SingletonTransfer

open scoped BigOperators

def rootLinkAvailable {q : ℕ} (v : Fin q → ℝ) (i : Fin q) : ℝ :=
  1 - 2 * v i + 2 * v i ^ 2 - ∑ j, v j ^ 2

def dataLinkMixedAvailable {q : ℕ} (v : Fin q → ℝ) : ℝ :=
  1 - (∑ j, v j ^ 2) - (1 - ∑ j, v j) ^ 2

def TernaryRootRepairConditions (q : ℕ) (κ ζ e a : ℝ) (v : Fin q → ℝ)
    (z ε : ℝ) : Prop :=
  z < 1 ∧ 0 < 1 - ∑ i, v i ∧ (∀ i, 0 < v i) ∧
    dataLinkMixedAvailable v + (a - κ ^ 2 / 32) * (1 - ∑ i, v i) ^ 2 < phi q 3 a - ε ∧
    (∀ i, rootLinkAvailable v i - (phi q 3 a - ε) < ζ * (1 - ∑ j, v j) ^ 2) ∧
    (∀ i j, rootLinkAvailable v i - (phi q 3 a - ε) < e * v j * (1 - ∑ r, v r)) ∧
    (∀ i j, (1 - (1 - z) * (v i + v j)) ^ 2 < phi q 3 a) ∧
    ∀ i, rootLinkAvailable (fun j => (1 - z) * v j) i - phi q 3 a <
      ζ * ((1 - z) * (1 - ∑ j, v j)) ^ 2

theorem sum_uniform_root_mass (q : ℕ) (hq : 0 < q) (s : ℝ) :
    (∑ _i : Fin q, s / q) = s := by
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  exact mul_div_cancel₀ s (Nat.cast_ne_zero.mpr hq.ne')

theorem sum_uniform_root_squares (q : ℕ) (hq : 0 < q) (s : ℝ) :
    (∑ _i : Fin q, (s / q) ^ 2) = s ^ 2 / q := by
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp

theorem rootLinkAvailable_uniform (q : ℕ) (hq : 0 < q) (s : ℝ) (i : Fin q) :
    rootLinkAvailable (fun _ : Fin q => s / q) i = ternaryRootDegree q s := by
  rw [rootLinkAvailable, sum_uniform_root_squares q hq]
  have hqR : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  unfold ternaryRootDegree
  field_simp
  ring

theorem dataLinkMixedAvailable_uniform (q : ℕ) (hq : 0 < q) (a s : ℝ) :
    dataLinkMixedAvailable (fun _ : Fin q => s / q) + a * (1 - s) ^ 2 =
      ternaryDataDegree q a s := by
  rw [dataLinkMixedAvailable, sum_uniform_root_mass q hq, sum_uniform_root_squares q hq]
  unfold ternaryDataDegree
  ring

theorem two_root_blocks_exclusion_at_balance (q : ℕ) (hq : 5 ≤ q)
    {s : ℝ} (hs0 : 0 < s) (hs1 : s ≤ 1) :
    (1 - 2 * s / q) ^ 2 < ternaryRootDegree q s := by
  have hqR : (5 : ℝ) ≤ q := Nat.cast_le.mpr hq
  have hqpos : (0 : ℝ) < q := by linarith only [hqR]
  let u : ℝ := s / q
  have hu : 0 < u := div_pos hs0 hqpos
  have hqu : (q : ℝ) * u = s := mul_div_cancel₀ _ hqpos.ne'
  have hu5 : u ≤ 1 / 5 := by
    apply (div_le_iff₀ hqpos).mpr
    linarith only [hqR, hs1]
  have hcoef : 0 < 2 - ((q : ℝ) + 2) * u := by
    nlinarith only [hqu, hu5, hs1]
  have hgap := mul_pos hu hcoef
  have he : ternaryRootDegree q s - (1 - 2 * s / q) ^ 2 =
      u * (2 - ((q : ℝ) + 2) * u) := by
    unfold ternaryRootDegree u
    field_simp
    ring
  exact sub_pos.mp (he.symm ▸ hgap)

theorem ternary_crossing_interior (q : ℕ) (hq : 5 ≤ q)
    {a s : ℝ} (ha : a < 1) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcross : ternaryDegreeGap q a s = 0) : s ∈ Set.Ioo (0 : ℝ) 1 := by
  obtain ⟨t, _, _, ht1, ht0, huniq⟩ := exists_ternary_degree_crossing q hq ha.le
  have he := huniq s hs hcross
  exact he ▸ ⟨ht0 ha, ht1⟩

/-- The exact optimum lies strictly inside every region needed in the
root-label extension argument. -/
theorem ternaryRootRepairConditions_at_balance (q : ℕ) (hq : 5 ≤ q)
    {κ ζ e a s : ℝ} (hκ : 0 < κ) (hζ : 0 < ζ) (he : 0 < e)
    (ha : a ≤ 1 - κ) (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hcross : ternaryDegreeGap q a s = 0) :
    TernaryRootRepairConditions q κ ζ e a (fun _ => s / q) 0 0 := by
  have hqpos : 0 < q := by omega
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hqpos
  have ha1 : a < 1 := by linarith only [ha, hκ]
  obtain ⟨hs0, hs1⟩ := ternary_crossing_interior q hq ha1 hs hcross
  obtain ⟨hroot, hdata⟩ := ternary_degrees_eq_phi_at_crossing q hq ha1.le hs hcross
  have ht : 0 < 1 - s := sub_pos.mpr hs1
  have hu : 0 < s / (q : ℝ) := div_pos hs0 hqR
  have hmixed := dataLinkMixedAvailable_uniform q hqpos a s
  rw [hdata] at hmixed
  refine ⟨by norm_num, ?_, (fun _ => hu), ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [sum_uniform_root_mass q hqpos] using ht
  · rw [sum_uniform_root_mass q hqpos, sub_zero]
    have hgap : 0 < κ ^ 2 / 32 * (1 - s) ^ 2 := by positivity
    nlinarith only [hmixed, hgap]
  · intro i
    rw [rootLinkAvailable_uniform q hqpos, hroot, sub_zero, sub_self,
      sum_uniform_root_mass q hqpos]
    positivity
  · intro i j
    rw [rootLinkAvailable_uniform q hqpos, hroot, sub_zero, sub_self,
      sum_uniform_root_mass q hqpos]
    exact mul_pos (mul_pos he hu) ht
  · intro i j
    have h := two_root_blocks_exclusion_at_balance q hq hs0 hs.2
    rw [hroot] at h
    convert h using 1
    ring
  · intro i
    simp only [sub_zero, one_mul]
    rw [rootLinkAvailable_uniform q hqpos, hroot, sub_self, sum_uniform_root_mass q hqpos]
    positivity

end SingletonTransfer
