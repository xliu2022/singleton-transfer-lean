module

public import SingletonTransfer.Regularity.RankProfileBalance

/-!
# Balance along an actual finite hierarchy

Profile restriction is surjective when the discarded alphabets are
nonempty. Hence the regularity of an actual hierarchy passes to each
truncation. Starting from any already balanced prefix, successive new
ranks add only their own profile-volume errors. One final error budget
controls every intermediate prefix, without revisiting older errors.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {r s : ℕ} {a : ℕ → ℕ}

/-- Every lower profile extends when just the discarded ranks have
nonempty alphabets. No realizability assumption on actual labels is used. -/
theorem truncateProfile_surjective (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j) :
    Function.Surjective (fun p : Profile I s a => truncateProfile p hrs) := by
  intro p
  let p' : Profile I s a := fun X =>
    if h : X.val.card ≤ r then
      p ⟨X.val, (mem_completeFaces r X.val).mpr
        ⟨((mem_completeFaces s X.val).mp X.property).1, h⟩⟩
    else
      ⟨0, ha X.val.card (Finset.mem_Ioc.mpr
        ⟨Nat.lt_of_not_ge h, ((mem_completeFaces s X.val).mp X.property).2⟩)⟩
  refine ⟨p', ?_⟩
  funext X
  have hX := ((mem_completeFaces r X.val).mp X.property).2
  have hX' : (rankFaceIncl hrs X).val.card ≤ r := hX
  dsimp only [truncateProfile, p']
  rw [dite_eq_left hX']
  rfl

variable {V : I → Type v} [∀ i, Fintype (V i)]

/-- A larger permitted volume error preserves balance. -/
theorem BalancedProfiles.mono_error {P : Labeling V s a} {σ σ' : ℝ}
    (h : BalancedProfiles P σ) (hle : σ ≤ σ') : BalancedProfiles P σ' := by
  intro p
  exact (h p).trans (mul_le_mul_of_nonneg_right hle
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))

variable [LinearOrder I]

/-- The actual lower-rank regularity follows from hierarchy regularity
and nonempty discarded alphabets, with no abstract extension premise. -/
theorem RegularCells.truncate_of_positive_alphabets
    {Q : Labeling V s a} {q : Finset I → ℕ} {δ : ℕ → ℝ}
    (hQ : RegularCells Q q δ) (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j) :
    RegularCells (Q.truncate hrs) q δ :=
  hQ.truncate hrs (truncateProfile_surjective hrs ha)

/-- Every actual intermediate hierarchy retains the initial balance,
paying exactly the weighted errors of the ranks subsequently added. -/
theorem balancedProfiles_truncations_of_regularCells
    (Q : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j)
    (hq : ∀ X : Finset I, r < X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Ioc r s, 0 ≤ δ j) (hreg : RegularCells Q q δ)
    {σ : ℝ} (hbase : BalancedProfiles (Q.truncate hrs) σ) :
    ∀ t : ℕ, r ≤ t → ∀ hts : t ≤ s,
      BalancedProfiles (Q.truncate hts)
        (σ + ∑ j ∈ Finset.Ioc r t, ((Fintype.card I).choose j : ℝ) * δ j *
          Fintype.card (Profile I j a)) := by
  intro t hrt
  induction t, hrt using Nat.le_induction with
  | base =>
      intro _
      simpa only [Finset.Ioc_self, Finset.sum_empty, add_zero] using hbase
  | succ t hrt ih =>
      intro hts
      have htle : t ≤ s := (Nat.le_succ t).trans hts
      have htnew : t + 1 ∈ Finset.Ioc r s :=
        Finset.mem_Ioc.mpr ⟨by omega, hts⟩
      have hRreg : RegularCells (Q.truncate hts) q δ :=
        hreg.truncate_of_positive_alphabets hts (by
          intro j hj
          exact ha j (Finset.mem_Ioc.mpr ⟨by have := (Finset.mem_Ioc.mp hj).1; omega,
            (Finset.mem_Ioc.mp hj).2⟩))
      have hb : BalancedProfiles ((Q.truncate hts).truncate (Nat.le_succ t))
          (σ + ∑ j ∈ Finset.Ioc r t, ((Fintype.card I).choose j : ℝ) * δ j *
            Fintype.card (Profile I j a)) := by
        rw [Labeling.truncate_trans]
        exact ih htle
      apply balancedProfiles_succ_of_regularCells (Q.truncate hts) q δ
        (hr.trans hrt) (ha (t + 1) htnew)
        (fun X hX => hq X (by omega) (by omega)) (hδ (t + 1) htnew) hRreg hb
      rw [Finset.sum_Ioc_succ_top hrt]
      exact le_of_eq (add_assoc _ _ _)

/-- The final hierarchy is covered by the same sum of only new-rank
errors. The initial prefix's old regularity budget is never reimposed. -/
theorem balancedProfiles_of_regularCells_from_prefix
    (Q : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j)
    (hq : ∀ X : Finset I, r < X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Ioc r s, 0 ≤ δ j) (hreg : RegularCells Q q δ)
    {σ : ℝ} (hbase : BalancedProfiles (Q.truncate hrs) σ) :
    BalancedProfiles Q
      (σ + ∑ j ∈ Finset.Ioc r s, ((Fintype.card I).choose j : ℝ) * δ j *
        Fintype.card (Profile I j a)) := by
  simpa only [Labeling.truncate_refl] using
    balancedProfiles_truncations_of_regularCells Q q δ hr hrs ha hq hδ hreg hbase
      s hrs le_rfl

omit [LinearOrder I] in
/-- The new-rank error sum increases along the actual rank sequence. -/
theorem hierarchy_balance_error_sum_mono (I : Type u) [Fintype I]
    (a : ℕ → ℕ) (δ : ℕ → ℝ) (r : ℕ) {t s : ℕ} (hts : t ≤ s)
    (hδ : ∀ j ∈ Finset.Ioc r s, 0 ≤ δ j) :
    (∑ j ∈ Finset.Ioc r t, ((Fintype.card I).choose j : ℝ) * δ j *
      Fintype.card (Profile I j a)) ≤
    ∑ j ∈ Finset.Ioc r s, ((Fintype.card I).choose j : ℝ) * δ j *
      Fintype.card (Profile I j a) := by
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hj).1,
      (Finset.mem_Ioc.mp hj).2.trans hts⟩
  · intro j hj _
    exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (hδ j hj)) (Nat.cast_nonneg _)

/-- A single final balance budget controls every intermediate prefix.
In particular a bound below one keeps their true profile volumes positive. -/
theorem balancedProfiles_truncations_of_final_budget
    (Q : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j)
    (hq : ∀ X : Finset I, r < X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Ioc r s, 0 ≤ δ j) (hreg : RegularCells Q q δ)
    {σ σ' : ℝ} (hbase : BalancedProfiles (Q.truncate hrs) σ)
    (hbudget : σ + ∑ j ∈ Finset.Ioc r s, ((Fintype.card I).choose j : ℝ) * δ j *
      Fintype.card (Profile I j a) ≤ σ') :
    ∀ t : ℕ, r ≤ t → ∀ hts : t ≤ s, BalancedProfiles (Q.truncate hts) σ' := by
  intro t hrt hts
  apply (balancedProfiles_truncations_of_regularCells Q q δ
    hr hrs ha hq hδ hreg hbase t hrt hts).mono_error
  have hmono := hierarchy_balance_error_sum_mono I a δ r hts hδ
  linarith

/-- Every complete actual profile at every stage has the required
positive volume. This conclusion needs only the final new-rank budget. -/
theorem profile_volumes_truncations_of_final_budget [∀ i, Nonempty (V i)]
    (Q : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (hr : 1 ≤ r) (hrs : r ≤ s)
    (ha : ∀ j ∈ Finset.Ioc r s, 0 < a j)
    (hq : ∀ X : Finset I, r < X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Ioc r s, 0 ≤ δ j) (hreg : RegularCells Q q δ)
    {σ σ' : ℝ} (hbase : BalancedProfiles (Q.truncate hrs) σ) (hσ' : σ' < 1)
    (hbudget : σ + ∑ j ∈ Finset.Ioc r s, ((Fintype.card I).choose j : ℝ) * δ j *
      Fintype.card (Profile I j a) ≤ σ') :
    ∀ t : ℕ, r ≤ t → ∀ hts : t ≤ s, ∀ p : Profile I t a,
      (1 - σ') * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I t a)) ≤
          (fiber (Q.truncate hts) p).card ∧
        ((fiber (Q.truncate hts) p).card : ℝ) ≤
          (1 + σ') * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I t a)) ∧
        (fiber (Q.truncate hts) p).Nonempty := by
  intro t hrt hts p
  have hb := balancedProfiles_truncations_of_final_budget Q q δ hr hrs ha hq hδ
    hreg hbase hbudget t hrt hts
  exact ⟨(hb.bounds p).1, (hb.bounds p).2, hb.fiber_nonempty hσ' p⟩

omit [LinearOrder I] in
/-- Once the final alphabets are fixed, smaller positive new-rank errors
meet every prefix balance budget while preserving every old error value. -/
theorem exists_hierarchy_balance_errors (I : Type u) [Fintype I]
    (r s : ℕ) (a : ℕ → ℕ) (η : ℕ → ℝ)
    (hη : ∀ j ∈ Finset.Ioc r s, 0 < η j) {τ : ℝ} (hτ : 0 < τ) :
    ∃ δ : ℕ → ℝ,
      (∀ j, j ≤ r → δ j = η j) ∧
      (∀ j ∈ Finset.Ioc r s, 0 < δ j ∧ δ j ≤ η j) ∧
      (∀ t : ℕ, t ≤ s →
        (∑ j ∈ Finset.Ioc r t, ((Fintype.card I).choose j : ℝ) * δ j *
          Fintype.card (Profile I j a)) ≤ τ) := by
  let w (j : ℕ) : ℝ := ((Fintype.card I).choose j : ℝ) *
    Fintype.card (Profile I j a)
  have hw : ∀ j, 0 ≤ w j := fun _ => mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  let W : ℝ := ∑ j ∈ Finset.Ioc r s, w j
  have hW : 0 ≤ W := Finset.sum_nonneg fun j _ => hw j
  let κ : ℝ := τ / (W + 1)
  have hκ : 0 < κ := div_pos hτ (by linarith)
  let δ (j : ℕ) : ℝ := if j ≤ r then η j else min (η j) κ
  have hδeq (j : ℕ) (hj : j ∈ Finset.Ioc r s) : δ j = min (η j) κ := by
    simp only [δ, ite_eq_right (Nat.not_le_of_lt (Finset.mem_Ioc.mp hj).1)]
  have hδ (j : ℕ) (hj : j ∈ Finset.Ioc r s) : 0 < δ j ∧ δ j ≤ η j := by
    rw [hδeq j hj]
    exact ⟨lt_min (hη j hj) hκ, min_le_left _ _⟩
  have htotal :
      (∑ j ∈ Finset.Ioc r s, ((Fintype.card I).choose j : ℝ) * δ j *
        Fintype.card (Profile I j a)) ≤ τ := by
    calc
      _ = ∑ j ∈ Finset.Ioc r s, w j * δ j := by
        apply Finset.sum_congr rfl
        intro j _
        dsimp only [w]
        ring
      _ ≤ ∑ j ∈ Finset.Ioc r s, w j * κ := by
        apply Finset.sum_le_sum
        intro j hj
        apply mul_le_mul_of_nonneg_left _ (hw j)
        rw [hδeq j hj]
        exact min_le_right _ _
      _ = W * κ := by rw [← Finset.sum_mul]
      _ ≤ (W + 1) * κ := mul_le_mul_of_nonneg_right (by linarith) hκ.le
      _ = τ := by
        dsimp only [κ]
        rw [mul_comm, div_mul_cancel₀ _ (by linarith : W + 1 ≠ 0)]
  refine ⟨δ, fun j hj => by simp only [δ, ite_eq_left hj], hδ, ?_⟩
  intro t hts
  exact (hierarchy_balance_error_sum_mono I a δ r hts
    (fun j hj => (hδ j hj).1.le)).trans htotal

end SingletonTransfer.Regularity.ComplexPartition
