module

public import SingletonTransfer.Regularity.BalancedProfileEdits
public import SingletonTransfer.Regularity.RankRegularity
public import SingletonTransfer.Regularity.CommonFaceTestCounts
public import SingletonTransfer.Regularity.CountingDeletions
public import Mathlib.Algebra.BigOperators.Intervals

/-!
# Profile balance while adding one rank

The complete lower profile is kept as the actual background set. Only the
new-rank constraints are counted. Their errors accumulate linearly in the
number of new faces, so an existing lower-profile balance is retained
without asking the old lower regularity errors to pay a new counting budget.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators

universe u v

attribute [local instance] Classical.propDecidable

namespace PartiteComplex

open LocalVertices

variable {I : Type u} [LinearOrder I] [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)]

/-- Count just the top constraints over a fixed actual lower domain.
No counting or regularity condition is imposed on the lower pattern. -/
theorem card_globalDomain_union_approx_top_product_full
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y))
    (L T : Finset (Finset I)) {k : ℕ} (hk : 0 < k)
    (hL : ∀ Y ∈ L, Y.card < k) (hT : ∀ X ∈ T, X.card = k)
    (hfaces : ∀ X ∈ T, ∀ Y, Y ⊆ X → 0 < Y.card → Y.card < X.card → Y ∈ L)
    (d δ : Finset I → ℝ)
    (hd : ∀ X ∈ T, d X ∈ Set.Icc (0 : ℝ) 1)
    (hδ : ∀ X ∈ T, 0 ≤ δ X)
    (hreg : ∀ X ∈ T, DiscrepancyOn (R X) (lowerDomain R X)
      (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) (d X) (δ X)) :
    |((globalDomain R (L ∪ T)).card : ℝ) -
      (∏ X ∈ T, d X) * (globalDomain R L).card| ≤
      (∑ X ∈ T, δ X) * (Fintype.card (∀ i, V i) : ℝ) := by
  let C (S : Finset (Finset I)) : ℝ := (globalDomain R (L ∪ S)).card
  let E (X : Finset I) : ℝ := δ X * (Fintype.card (∀ i, V i) : ℝ)
  have hstep : ∀ S : Finset (Finset I), S ⊆ T → True → S.Nonempty →
      ∃ X ∈ S, True ∧ |C S - d X * C (S.erase X)| ≤ E X := by
    intro S hST _ hS
    obtain ⟨X, hX⟩ := hS
    have hXT := hST hX
    refine ⟨X, hX, trivial, ?_⟩
    have hno : ∀ Y ∈ L ∪ S.erase X, ¬ X ⊆ Y := by
      intro Y hY hXY
      rcases Finset.mem_union.mp hY with hYL | hYS
      · have hc := Finset.card_le_card hXY
        have := hL Y hYL
        rw [hT X hXT] at hc
        omega
      · have hYS' := Finset.mem_erase.mp hYS
        have heq : X = Y := Finset.eq_of_subset_of_card_le hXY (by
          rw [hT X hXT, hT Y (hST hYS'.2)])
        exact hYS'.1 heq.symm
    have hs := globalDomain_insert_discrepancy_le_full
      R (L ∪ S.erase X) (⟨X, rfl⟩ : Face X.card I)
      (by rw [hT X hXT]; exact hk) hno (lowerDomain R X)
      (fiber_subset_lowerDomain R (L ∪ S.erase X) X
        (fun Y hYX hY hcard => Finset.mem_union_left _ (hfaces X hXT Y hYX hY hcard)))
      (hδ X hXT) (hreg X hXT)
    have heq : insert X (L ∪ S.erase X) = L ∪ S := by
      ext Y
      by_cases hYX : Y = X
      · subst Y
        simp [hX]
      · simp [hYX]
    simpa only [heq, C, E] using hs
  have ht := Counting.approx_product_of_admissible_deletions C (fun _ => True)
    T d E hd trivial hstep
  simpa only [C, E, Finset.union_empty, Finset.sum_mul] using ht

/-- Uniform new-rank density and discrepancy give the exact binomial
factor while leaving the complete lower-domain count untouched. -/
theorem card_completeDomain_approx_previous_rank
    (R : ∀ Y : Finset I, Finset (LocalVertices V Y)) (r : ℕ)
    {d γ : ℝ} (hd : d ∈ Set.Icc (0 : ℝ) 1) (hγ : 0 ≤ γ)
    (hreg : ∀ X : Finset I, X.card = r + 1 →
      DiscrepancyOn (R X) (lowerDomain R X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I)) d γ) :
    |((globalDomain R (completeFaces (r + 1))).card : ℝ) -
      d ^ (Fintype.card I).choose (r + 1) *
        (globalDomain R (completeFaces r)).card| ≤
      ((Fintype.card I).choose (r + 1) : ℝ) * γ *
        (Fintype.card (∀ i, V i) : ℝ) := by
  let T := Finset.powersetCard (r + 1) (Finset.univ : Finset I)
  have hT : ∀ X ∈ T, X.card = r + 1 := by
    intro X hX
    exact (Finset.mem_powersetCard.mp hX).2
  have hfaces : ∀ X ∈ T, ∀ Y : Finset I, Y ⊆ X → 0 < Y.card →
      Y.card < X.card → Y ∈ completeFaces r := by
    intro X hX Y _ hY hYX
    exact (mem_completeFaces r Y).mpr ⟨hY, by rw [hT X hX] at hYX; omega⟩
  have heq : completeFaces (I := I) r ∪ T = completeFaces (r + 1) := by
    ext X
    simp only [Finset.mem_union, mem_completeFaces, T, Finset.mem_powersetCard,
      Finset.subset_univ, true_and]
    omega
  have ht := card_globalDomain_union_approx_top_product_full R
    (completeFaces r) T (Nat.succ_pos r)
    (fun Y hY => Nat.lt_succ_of_le ((mem_completeFaces r Y).mp hY).2)
    hT hfaces (fun _ => d) (fun _ => γ) (fun _ _ => hd) (fun _ _ => hγ)
    (fun X hX => hreg X (hT X hX))
  simpa only [heq, Finset.prod_const, Finset.sum_const, nsmul_eq_mul,
    T, Finset.card_powersetCard, Finset.card_univ] using ht

end PartiteComplex

namespace ComplexPartition

open PartiteComplex

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {r : ℕ} {a : ℕ → ℕ}

omit [LinearOrder I] in
/-- The added rank contributes exactly one alphabet factor per new face. -/
theorem card_profile_succ (I : Type u) [Fintype I] (r : ℕ) (a : ℕ → ℕ) :
    Fintype.card (Profile I (r + 1) a) =
      Fintype.card (Profile I r a) * a (r + 1) ^ (Fintype.card I).choose (r + 1) := by
  rw [card_profile, card_profile, Finset.prod_Icc_succ_top (by omega)]

omit [LinearOrder I] in
/-- The old global domain is exactly the actual truncated-profile fibre. -/
theorem fiber_truncate_eq_globalDomain (Q : Labeling V (r + 1) a)
    (p : Profile I (r + 1) a) :
    fiber (Q.truncate (Nat.le_succ r)) (truncateProfile p (Nat.le_succ r)) =
      LocalVertices.globalDomain (relation Q p) (completeFaces r) := by
  rw [fiber_eq_globalDomain]
  ext x
  simp only [LocalVertices.mem_globalDomain]
  constructor <;> intro hx X hX
  · rw [← relation_truncate Q p (Nat.le_succ r) X
      ((mem_completeFaces r X).mp hX).2]
    exact hx X hX
  · rw [relation_truncate Q p (Nat.le_succ r) X
      ((mem_completeFaces r X).mp hX).2]
    exact hx X hX

/-- A new-rank counting error compares the actual new fibre to its actual
old fibre. No regularity error from an older rank occurs in the estimate. -/
theorem card_fiber_approx_truncate_of_top_regularity
    (Q : Labeling V (r + 1) a) (p : Profile I (r + 1) a)
    (ha : 0 < a (r + 1)) {γ : ℝ} (hγ : 0 ≤ γ)
    (hreg : ∀ X : Finset I, X.card = r + 1 →
      (lowerDomain (relation Q p) X).Nonempty →
      RegularOn (relation Q p X) (lowerDomain (relation Q p) X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I))
        ((a (r + 1) : ℝ)⁻¹) γ) :
    |((fiber Q p).card : ℝ) -
      ((a (r + 1) : ℝ)⁻¹) ^ (Fintype.card I).choose (r + 1) *
        (fiber (Q.truncate (Nat.le_succ r))
          (truncateProfile p (Nat.le_succ r))).card| ≤
      ((Fintype.card I).choose (r + 1) : ℝ) * γ *
        (Fintype.card (∀ i, V i) : ℝ) := by
  let : DecidableEq I := Classical.decEq I
  rw [fiber_eq_globalDomain Q p, fiber_truncate_eq_globalDomain]
  apply card_completeDomain_approx_previous_rank (relation Q p) r
    (reciprocal_mem_unit_interval ha) hγ
  intro X hX
  by_cases hΩ : (lowerDomain (relation Q p) X).Nonempty
  · exact (hreg X hX hΩ).discrepancyOn (reciprocal_mem_unit_interval ha) hγ
  · have hempty : lowerDomain (relation Q p) X = ∅ :=
      Finset.not_nonempty_iff_eq_empty.mp hΩ
    intro B _ hBΩ
    have hB : B = ∅ := Finset.subset_empty.mp (hempty ▸ hBΩ)
    simp only [hB, hempty, discrepancy, Finset.inter_empty, Finset.card_empty,
      Nat.cast_zero, mul_zero, sub_self, abs_zero, le_refl]

/-- Existing balance is preserved by paying only the new-rank error.
The budget may be chosen after the enlarged alphabet has been fixed. -/
theorem balancedProfiles_succ_of_top_regularity
    (Q : Labeling V (r + 1) a) (ha : 0 < a (r + 1))
    {γ σ σ' : ℝ} (hγ : 0 ≤ γ)
    (hbase : BalancedProfiles (Q.truncate (Nat.le_succ r)) σ)
    (hreg : ∀ p : Profile I (r + 1) a, ∀ X : Finset I, X.card = r + 1 →
      (lowerDomain (relation Q p) X).Nonempty →
      RegularOn (relation Q p X) (lowerDomain (relation Q p) X)
        (FacePartition.FaceTest 1 (⟨X, rfl⟩ : Face X.card I))
        ((a (r + 1) : ℝ)⁻¹) γ)
    (hbudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * γ *
      Fintype.card (Profile I (r + 1) a) ≤ σ') : BalancedProfiles Q σ' := by
  intro p
  let p₀ := truncateProfile p (Nat.le_succ r)
  let D : ℝ := ((a (r + 1) : ℝ)⁻¹) ^ (Fintype.card I).choose (r + 1)
  let N : ℝ := Fintype.card (∀ i, V i)
  let L : ℝ := Fintype.card (Profile I (r + 1) a)
  let L₀ : ℝ := Fintype.card (Profile I r a)
  have hL : 0 < L := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hL₀ : 0 < L₀ := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p₀⟩)
  have hM : (0 : ℝ) < a (r + 1) := Nat.cast_pos.mpr ha
  have hD : 0 ≤ D := by dsimp only [D]; positivity
  have hcount := card_fiber_approx_truncate_of_top_regularity Q p ha hγ (hreg p)
  have hscale : D * (N / L₀) = N / L := by
    dsimp only [D, N, L₀, L]
    rw [card_profile_succ, Nat.cast_mul, Nat.cast_pow, inv_pow]
    field_simp
  have hscaled :
      |D * (fiber (Q.truncate (Nat.le_succ r)) p₀).card - N / L| ≤
        σ * (N / L) := by
    rw [← hscale, ← mul_sub, abs_mul, abs_of_nonneg hD]
    have hb := mul_le_mul_of_nonneg_left (hbase p₀) hD
    simpa only [p₀, N, L₀, mul_assoc, mul_left_comm, mul_comm] using hb
  have htri := abs_sub_le ((fiber Q p).card : ℝ)
    (D * (fiber (Q.truncate (Nat.le_succ r)) p₀).card) (N / L)
  have hsum :
      ((Fintype.card I).choose (r + 1) : ℝ) * γ * N + σ * (N / L) =
        (σ + ((Fintype.card I).choose (r + 1) : ℝ) * γ * L) * (N / L) := by
    field_simp
    ring
  calc
    _ ≤ ((Fintype.card I).choose (r + 1) : ℝ) * γ * N + σ * (N / L) :=
      htri.trans (add_le_add hcount hscaled)
    _ = _ := hsum
    _ ≤ σ' * (N / L) := mul_le_mul_of_nonneg_right hbudget
      (div_nonneg (Nat.cast_nonneg _) hL.le)

/-- The usual hierarchy interface supplies the new-rank hypotheses. Its
older error coordinates need no further counting budget. -/
theorem balancedProfiles_succ_of_regularCells
    (Q : Labeling V (r + 1) a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (ha : 0 < a (r + 1))
    (hq : ∀ X : Finset I, X.card = r + 1 → 0 < q X)
    (hδ : 0 ≤ δ (r + 1)) (hreg : RegularCells Q q δ)
    {σ σ' : ℝ} (hbase : BalancedProfiles (Q.truncate (Nat.le_succ r)) σ)
    (hbudget : σ + ((Fintype.card I).choose (r + 1) : ℝ) * δ (r + 1) *
      Fintype.card (Profile I (r + 1) a) ≤ σ') : BalancedProfiles Q σ' := by
  let : DecidableEq I := Classical.decEq I
  apply balancedProfiles_succ_of_top_regularity Q ha hδ hbase ?_ hbudget
  intro p X hX hΩ
  have h := (regularCells_iff_faceTest Q q δ).mp hreg p X
    (by omega) (by omega) hΩ
  have ht := FacePartition.regularOn_faceTest_of_le
    (e := (⟨X, rfl⟩ : Face X.card I)) h Nat.zero_lt_one
    (Nat.succ_le_of_lt (hq X hX))
  simpa only [hX] using ht

omit [LinearOrder I] in
/-- Once the enlarged alphabet is fixed, a positive new-rank tolerance
can meet any requested error ceiling and any positive balance margin.
The old-rank errors do not enter this choice. -/
theorem exists_rank_balance_tolerance (I : Type u) [Fintype I]
    (r : ℕ) (a : ℕ → ℕ) {σ σ' η : ℝ} (hσ : σ < σ') (hη : 0 < η) :
    ∃ γ : ℝ, 0 < γ ∧ γ ≤ η ∧
      σ + ((Fintype.card I).choose (r + 1) : ℝ) * γ *
        Fintype.card (Profile I (r + 1) a) ≤ σ' := by
  let C : ℝ := ((Fintype.card I).choose (r + 1) : ℝ) *
    Fintype.card (Profile I (r + 1) a)
  have hC : 0 ≤ C := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hden : 0 < C + 1 := by linarith
  let γ : ℝ := min η ((σ' - σ) / (C + 1))
  have hγ : 0 < γ := lt_min hη (div_pos (sub_pos.mpr hσ) hden)
  have hbudget : (C + 1) * γ ≤ σ' - σ := by
    have h := (le_div_iff₀ hden).mp (min_le_right η ((σ' - σ) / (C + 1)))
    simpa only [γ, mul_comm] using h
  refine ⟨γ, hγ, min_le_left _ _, ?_⟩
  have hCγ : C * γ ≤ (C + 1) * γ :=
    mul_le_mul_of_nonneg_right (by linarith) hγ.le
  have hid : ((Fintype.card I).choose (r + 1) : ℝ) * γ *
      Fintype.card (Profile I (r + 1) a) = C * γ := by
    dsimp only [C]
    ring
  rw [hid]
  linarith

end ComplexPartition

end SingletonTransfer.Regularity
