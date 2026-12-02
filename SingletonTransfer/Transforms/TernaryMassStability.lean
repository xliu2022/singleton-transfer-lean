module

public import SingletonTransfer.Transforms.TernaryMassUniqueness
public import SingletonTransfer.Transforms.CompactStability

/-!
# Uniform stability of the ternary root-mass vector

The error tolerance is selected before the original data density. The
compact domain includes that density, its actual crossing, and all root
masses. Uniqueness at zero deficit is proved algebraically in the imported
module, so no stability hypothesis is assumed.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators

def ternaryMassDomain (q : ℕ) : Set (ℝ × ℝ × (Fin q → ℝ)) :=
  {z | z.1 ∈ Set.Icc (0 : ℝ) 1 ∧ z.2.1 ∈ Set.Icc (0 : ℝ) 1 ∧
    z.2.2 ∈ Set.Icc (fun _ => (0 : ℝ)) (fun _ => 1) ∧
    ternaryDegreeGap q z.1 z.2.1 = 0 ∧ (∑ i, z.2.2 i) ≤ 1}

def ternaryMassDeficit (q : ℕ) (z : ℝ × ℝ × (Fin q → ℝ)) : ℝ :=
  max (phi q 3 z.1 - ternaryRootDegree q (∑ i, z.2.2 i))
    (phi q 3 z.1 - (1 - (∑ i, z.2.2 i ^ 2) -
      (1 - z.1) * (1 - ∑ i, z.2.2 i) ^ 2))

def ternaryMassDeviation (q : ℕ) (z : ℝ × ℝ × (Fin q → ℝ)) : ℝ :=
  |(∑ i, z.2.2 i) - z.2.1| + ∑ i, |z.2.2 i - z.2.1 / q|

theorem isCompact_ternaryMassDomain (q : ℕ) : IsCompact (ternaryMassDomain q) := by
  have hbox : IsCompact (Set.Icc (0 : ℝ) 1 ×ˢ
      (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (fun _ : Fin q => (0 : ℝ)) (fun _ => 1))) :=
    isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)
  have hgap : Continuous (fun z : ℝ × ℝ × (Fin q → ℝ) =>
      ternaryDegreeGap q z.1 z.2.1) := by
    unfold ternaryDegreeGap
    fun_prop
  have hsum : Continuous (fun z : ℝ × ℝ × (Fin q → ℝ) => ∑ i, z.2.2 i) := by
    fun_prop
  have he : ternaryMassDomain q =
      (Set.Icc (0 : ℝ) 1 ×ˢ (Set.Icc (0 : ℝ) 1 ×ˢ
        Set.Icc (fun _ : Fin q => (0 : ℝ)) (fun _ => 1))) ∩
      {z | ternaryDegreeGap q z.1 z.2.1 = 0 ∧ (∑ i, z.2.2 i) ≤ 1} := by
    ext z
    simp only [ternaryMassDomain, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_prod]
    tauto
  rw [he]
  exact hbox.inter_right ((isClosed_eq hgap continuous_const).inter
    (isClosed_le hsum continuous_const))

theorem continuous_ternaryMassDeficit (q : ℕ) : Continuous (ternaryMassDeficit q) := by
  have hphi : Continuous (fun z : ℝ × ℝ × (Fin q → ℝ) => phi q 3 z.1) :=
    (continuous_phi q 3).comp continuous_fst
  unfold ternaryMassDeficit ternaryRootDegree
  fun_prop

theorem continuous_ternaryMassDeviation (q : ℕ) : Continuous (ternaryMassDeviation q) := by
  unfold ternaryMassDeviation
  fun_prop

theorem ternaryMassDeviation_eq_zero_of_deficit_nonpos (q : ℕ) (hq : 5 ≤ q)
    {z : ℝ × ℝ × (Fin q → ℝ)} (hz : z ∈ ternaryMassDomain q)
    (hf : ternaryMassDeficit q z ≤ 0) : ternaryMassDeviation q z = 0 := by
  obtain ⟨ha, hs, hv, hcross, hsum⟩ := hz
  obtain ⟨hroot, hdata⟩ := max_le_iff.mp hf
  have hr : phi q 3 z.1 ≤ ternaryRootDegree q (∑ i, z.2.2 i) := by
    linarith only [hroot]
  have hd : phi q 3 z.1 ≤ 1 - (∑ i, z.2.2 i ^ 2) -
      (1 - z.1) * (1 - ∑ i, z.2.2 i) ^ 2 := by
    linarith only [hdata]
  obtain ⟨he, hi⟩ := eq_ternary_balance_of_mass_bounds q hq ha.2 hs hcross
    z.2.2 hv.1 hsum hr hd
  unfold ternaryMassDeviation
  rw [he]
  simp only [hi, sub_self, abs_zero,
    Finset.sum_const_zero, add_zero]

/-- A single tolerance works for every original data density in `[0,1]`
and every finite root-mass vector. -/
theorem exists_uniform_ternary_mass_stability (q : ℕ) (hq : 5 ≤ q)
    {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ a s : ℝ, a ∈ Set.Icc (0 : ℝ) 1 →
      s ∈ Set.Icc (0 : ℝ) 1 → ternaryDegreeGap q a s = 0 →
      ∀ v : Fin q → ℝ, (∀ i, 0 ≤ v i) → (∑ i, v i) ≤ 1 →
      phi q 3 a - δ ≤ ternaryRootDegree q (∑ i, v i) →
      phi q 3 a - δ ≤ 1 - (∑ i, v i ^ 2) - (1 - a) * (1 - ∑ i, v i) ^ 2 →
      |(∑ i, v i) - s| < η ∧ ∀ i, |v i - s / q| < η := by
  obtain ⟨δ, hδ, hδspec⟩ := exists_uniform_compact_stability (isCompact_ternaryMassDomain q)
    (continuous_ternaryMassDeficit q) (continuous_ternaryMassDeviation q)
    (fun z hz hf => ternaryMassDeviation_eq_zero_of_deficit_nonpos q hq hz hf) hη
  refine ⟨δ, hδ, ?_⟩
  intro a s ha hs hcross v hv hsum hroot hdata
  have hvone (i : Fin q) : v i ≤ 1 :=
    (Finset.single_le_sum (fun j _ => hv j) (Finset.mem_univ i)).trans hsum
  have hz : (a, s, v) ∈ ternaryMassDomain q :=
    ⟨ha, hs, ⟨hv, hvone⟩, hcross, hsum⟩
  have hf : ternaryMassDeficit q (a, s, v) ≤ δ := by
    apply max_le
    · change phi q 3 a - ternaryRootDegree q (∑ i, v i) ≤ δ
      linarith only [hroot]
    · change phi q 3 a - (1 - (∑ i, v i ^ 2) - (1 - a) * (1 - ∑ i, v i) ^ 2) ≤ δ
      linarith only [hdata]
  have hdev := hδspec (a, s, v) hz hf
  change |(∑ i, v i) - s| + ∑ i, |v i - s / q| < η at hdev
  have hnonneg : 0 ≤ ∑ i, |v i - s / q| := Finset.sum_nonneg fun i _ => abs_nonneg _
  constructor
  · linarith only [hdev, hnonneg]
  · intro i
    have hi := Finset.single_le_sum (fun j _ => abs_nonneg (v j - s / q))
      (Finset.mem_univ i)
    linarith only [hdev, hi, abs_nonneg ((∑ i, v i) - s)]

end SingletonTransfer
