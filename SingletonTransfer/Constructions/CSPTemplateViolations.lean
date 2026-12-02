module

public import SingletonTransfer.Constructions.CSPSupportTemplate
public import SingletonTransfer.Regularity.UnaryProfileMass

/-!
# Actual host violations from a satisfying support template

Pulling a template assignment to the coarse vertex cells costs exactly the
small/repeated profile mass, the support density threshold, and the actual
weighted coarse-to-selected density error. All quantities count actual
forbidden clauses of the original host.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.FiniteCSP

open scoped BigOperators
open Regularity Regularity.UnaryPartition WeightedKernel Reduced.Sampling

universe u v
attribute [local instance] Classical.propDecidable

variable {k : ℕ} {V : Type u} [Fintype V] {L : Type v}

/-- On a distinct active profile, a satisfied template leaves only a
low-density host clause relation and its actual coarse/fine error. -/
theorem mass_violated_inter_profile_le
    (H : System k V L) (P Q : UnaryPartition V) {κ τ : ℝ}
    (hτ : 0 ≤ τ) (b : Fin P.size → Fin Q.size) (σ : Fin P.size → L)
    (hσ : (supportTemplate H P Q κ τ b).Satisfies σ)
    (ℓ : Fin k → L) (a : Fin k → Fin P.size) (ha : a ∈ P.goodProfiles (Fin k) κ) :
    mass (uniformWeight (Fin k → V))
      (H.violated (σ ∘ P.label) ℓ ∩ labelCell (P.profile (Fin k)) a) ≤
      (∏ i, P.labelMass (a i)) *
        (τ + |relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) -
          relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a)|) := by
  have hw : 0 ≤ ∏ i, P.labelMass (a i) :=
    Finset.prod_nonneg fun i _ => P.labelMass_nonneg (a i)
  by_cases hl : ∀ i, σ (a i) = ℓ i
  · have hden : relativeDensity (H.relations ℓ)
        (labelCell (Q.profile (Fin k)) (b ∘ a)) < τ := by
      by_contra hn
      obtain ⟨i, hi⟩ := hσ ℓ a ((mem_supportTemplate H P Q κ τ b ℓ a).mpr
        ⟨ha, le_of_not_gt hn⟩)
      exact hi (hl i)
    have hpoint : relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a) ≤
        τ + |relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) -
          relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a)| := by
      have hab := neg_le_abs (relativeDensity (H.relations ℓ)
        (labelCell (Q.profile (Fin k)) (b ∘ a)) -
          relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a))
      linarith only [hab, hden]
    have hm : mass (uniformWeight (Fin k → V))
        (H.violated (σ ∘ P.label) ℓ ∩ labelCell (P.profile (Fin k)) a) ≤
        mass (uniformWeight (Fin k → V))
          (H.relations ℓ ∩ labelCell (P.profile (Fin k)) a) := by
      apply mass_mono (fun x => by dsimp [uniformWeight]; positivity)
      intro x hx
      exact Finset.mem_inter.mpr
        ⟨((H.mem_violated _ _ _).mp (Finset.mem_inter.mp hx).1).1, (Finset.mem_inter.mp hx).2⟩
    rw [P.mass_inter_profile_eq (H.relations ℓ) a] at hm
    exact hm.trans (mul_le_mul_of_nonneg_left hpoint hw)
  · have he : H.violated (σ ∘ P.label) ℓ ∩ labelCell (P.profile (Fin k)) a = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      obtain ⟨hv, hp⟩ := Finset.mem_inter.mp hx
      have hlabels := ((H.mem_violated _ _ _).mp hv).2
      have hprofile := (mem_labelCell _ _ _).mp hp
      apply hl
      intro i
      have hi : P.label (x i) = a i := congrFun hprofile i
      have hh := hlabels i
      change σ (P.label (x i)) = ℓ i at hh
      simpa only [hi] using hh
    rw [he]
    exact mul_nonneg hw (add_nonneg hτ (abs_nonneg _))

variable [Nonempty V]

/-- One forbidden assignment pays only one discarded-profile probability. -/
theorem mass_violated_le
    (H : System k V L) (P Q : UnaryPartition V) {κ τ : ℝ}
    (hτ : 0 ≤ τ) (b : Fin P.size → Fin Q.size) (σ : Fin P.size → L)
    (hσ : (supportTemplate H P Q κ τ b).Satisfies σ) (ℓ : Fin k → L) :
    mass (uniformWeight (Fin k → V)) (H.violated (σ ∘ P.label) ℓ) ≤
      P.discardedProfileMass (Fin k) κ + τ +
        ∑ a ∈ P.goodProfiles (Fin k) κ, (∏ i, P.labelMass (a i)) *
          |relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) -
            relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a)| := by
  let R := H.violated (σ ∘ P.label) ℓ
  let A := P.goodProfiles (Fin k) κ
  let f := fun a => mass (uniformWeight (Fin k → V)) (R ∩ labelCell (P.profile (Fin k)) a)
  let e := fun a => (∏ i, P.labelMass (a i)) *
    |relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) -
      relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a)|
  have hgood : (∑ a ∈ A, f a) ≤ τ + ∑ a ∈ A, e a := by
    calc
      _ ≤ ∑ a ∈ A, (∏ i, P.labelMass (a i)) *
          (τ + |relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) -
            relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a)|) :=
        Finset.sum_le_sum fun a ha => mass_violated_inter_profile_le H P Q hτ b σ hσ ℓ a ha
      _ = (∑ a ∈ A, ∏ i, P.labelMass (a i)) * τ + ∑ a ∈ A, e a := by
        simp only [mul_add, Finset.sum_add_distrib, Finset.sum_mul, e]
      _ ≤ _ := add_le_add
        (by simpa only [one_mul] using
          mul_le_mul_of_nonneg_right (P.sum_goodProfile_weight_le_one (J := Fin k) κ) hτ) le_rfl
  have hbad : (∑ a ∈ Aᶜ, f a) ≤ P.discardedProfileMass (Fin k) κ := by
    apply Finset.sum_le_sum
    intro a _
    calc
      _ ≤ mass (uniformWeight (Fin k → V)) (labelCell (P.profile (Fin k)) a) :=
        mass_mono (fun x => by dsimp [uniformWeight]; positivity) Finset.inter_subset_right
      _ = ∏ i, P.labelMass (a i) := P.cellMass_profile_eq_prod a
  calc
    _ = (∑ a ∈ A, f a) + ∑ a ∈ Aᶜ, f a := by
      rw [Finset.sum_add_sum_compl]
      exact (P.sum_mass_inter_profile R).symm
    _ ≤ (τ + ∑ a ∈ A, e a) + P.discardedProfileMass (Fin k) κ := add_le_add hgood hbad
    _ = _ := by ring

variable [Fintype L]

/-- The normalized actual violated-clause count has the promised three costs. -/
theorem violationCount_div_le
    (H : System k V L) (P Q : UnaryPartition V) {κ τ : ℝ}
    (hτ : 0 ≤ τ) (b : Fin P.size → Fin Q.size) (σ : Fin P.size → L)
    (hσ : (supportTemplate H P Q κ τ b).Satisfies σ) :
    (H.violationCount (σ ∘ P.label) : ℝ) / (Fintype.card V : ℝ)^k ≤
      (Fintype.card L : ℝ)^k * (P.discardedProfileMass (Fin k) κ + τ) +
        P.selectedDensityError Q κ H.relations b := by
  have heq : (H.violationCount (σ ∘ P.label) : ℝ) / (Fintype.card V : ℝ)^k =
      ∑ ℓ, mass (uniformWeight (Fin k → V)) (H.violated (σ ∘ P.label) ℓ) := by
    simp only [System.violationCount, Nat.cast_sum, Finset.sum_div,
      mass_uniform, Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  rw [heq]
  calc
    _ ≤ ∑ ℓ, (P.discardedProfileMass (Fin k) κ + τ +
        ∑ a ∈ P.goodProfiles (Fin k) κ, (∏ i, P.labelMass (a i)) *
          |relativeDensity (H.relations ℓ) (labelCell (Q.profile (Fin k)) (b ∘ a)) -
            relativeDensity (H.relations ℓ) (labelCell (P.profile (Fin k)) a)|) :=
      Finset.sum_le_sum fun ℓ _ => mass_violated_le H P Q hτ b σ hσ ℓ
    _ = _ := by
      simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow,
        selectedDensityError]
      ring

/-- Concrete actual violations after discarding small and repeated profiles. -/
theorem violationCount_le_of_cap
    (H : System k V L) (P Q : UnaryPartition V) {κ τ B β ε : ℝ}
    (hκ : 0 ≤ κ) (hτ : 0 ≤ τ) (hB : 0 ≤ B)
    (hcap : ∀ a, P.labelMass a ≤ B)
    (b : Fin P.size → Fin Q.size) (σ : Fin P.size → L)
    (hσ : (supportTemplate H P Q κ τ b).Satisfies σ)
    (herror : P.selectedDensityError Q κ H.relations b ≤ β)
    (hbudget : (Fintype.card L : ℝ)^k *
      ((k : ℝ)^2 * B + (k : ℝ) * P.size * κ + τ) + β ≤ ε) :
    (H.violationCount (σ ∘ P.label) : ℝ) ≤ ε * (Fintype.card V : ℝ)^k := by
  have hd := P.discardedProfileMass_le (J := Fin k) hκ hB hcap
  simp only [Fintype.card_fin] at hd
  have h := (violationCount_div_le H P Q hτ b σ hσ).trans
    (add_le_add (mul_le_mul_of_nonneg_left (add_le_add hd le_rfl)
      (pow_nonneg (Nat.cast_nonneg _) k)) herror)
  exact (div_le_iff₀ (pow_pos (Nat.cast_pos.mpr Fintype.card_pos) k)).mp (h.trans hbudget)

end SingletonTransfer.FiniteCSP
