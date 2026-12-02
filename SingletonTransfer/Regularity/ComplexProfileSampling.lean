module

public import SingletonTransfer.Regularity.ComplexProfileRestriction
public import SingletonTransfer.Regularity.ProfileSampling
public import SingletonTransfer.Regularity.CleaningTransversals

/-!
# Sampling and cleaning complete label profiles

Independent uniform labels on all ambient faces induce the uniform complete
profile on every chosen index subset. Consequently local bad-profile
fractions are exact global expectations. A finite average then selects one
common global label profile and one index set with simultaneous local control.
Local vertex realizations are supplied separately by lower-complex counts.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex Reduced.Sampling WeightedKernel

universe u

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {s : ℕ} {a : ℕ → ℕ}

/-- Positive label counts on the relevant ranks give complete label profiles. -/
theorem profile_nonempty_of_pos (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j) :
    Nonempty (Profile I s a) := by
  refine ⟨fun X => ⟨0, ?_⟩⟩
  exact ha X.val.card (Finset.mem_Icc.mpr ((mem_completeFaces s X.val).mp X.property))

private theorem average_congr_fintype {T : Type u} {F₁ F₂ : Fintype T}
    {g h : T → ℝ} (heq : ∀ x, g x = h x) :
    @average T F₁ g = @average T F₂ h := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  cases hF
  exact congrArg (@average T F₁) (funext heq)

/-- The restricted complete profile is exactly uniform, including the
rank-preserving casts used by the actual face inclusion. -/
theorem average_restrictProfile (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (X : Finset I) (g : Profile X s a → ℝ) :
    average (fun p : Profile I s a => g (restrictProfile p X)) = average g := by
  let : ∀ Y : ↥(completeFaces (I := I) s), Nonempty (Fin (a Y.val.card)) :=
    fun Y => ⟨⟨0, ha Y.val.card
      (Finset.mem_Icc.mpr ((mem_completeFaces s Y.val).mp Y.property))⟩⟩
  convert ProfileSampling.average_reindex_equiv
    (J := ↥(completeFaces (I := I) s))
    (V := fun Y => Fin (a Y.val.card))
    (A := ↥(completeFaces (I := X) s))
    (W := fun Y => Fin (a Y.val.card)) (liftFace (s := s) X)
    (fun Y => (Fin.castOrderIso (congrArg a (card_liftFace (s := s) X Y))).toEquiv) g
    using 1
  · apply average_congr_fintype
    intro p
    rfl
  · apply average_congr_fintype
    intro p
    rfl

/-- Bad-profile frequency equals the probability of its occurrence under
one global independent label assignment. -/
theorem average_restrictProfile_bad (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (X : Finset I) (B : Finset (Profile X s a)) :
    average (fun p : Profile I s a => indicator B (restrictProfile p X)) =
      ProfileMass.fraction B :=
  (average_restrictProfile ha X (indicator B)).trans (ProfileSampling.average_indicator B)

theorem mean_uniform_restrictProfile_bad (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (X : Finset I) (B : Finset (Profile X s a)) :
    mean (uniformWeight (Profile I s a))
        (fun p => indicator B (restrictProfile p X)) = ProfileMass.fraction B := by
  rw [← average_eq_mean, average_restrictProfile_bad ha]

variable {k m : ℕ}

/-- The global expected total is the exact sum of the local uniform means. -/
theorem mean_total_restrictProfile (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (w : ∀ e : Face k I, Profile e.val s a → ℝ) :
    mean (uniformWeight (Profile I s a))
        (fun p => ∑ e : Face k I, w e (restrictProfile p e.val)) =
      ∑ e : Face k I, average (w e) := by
  rw [mean_sum]
  apply Finset.sum_congr rfl
  intro e _
  rw [← average_eq_mean, average_restrictProfile ha]

/-- One common global label profile and one actual `m`-set control all local
weights simultaneously. Only the sum of the local means is assumed. -/
theorem exists_profile_subset_of_local_averages
    (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (w : ∀ e : Face k I, Profile e.val s a → ℝ)
    (hw : ∀ e q, 0 ≤ w e q) (hkm : k ≤ m) (hmn : m ≤ Fintype.card I)
    {ε τ : ℝ}
    (havg : (∑ e : Face k I, average (w e)) ≤
      ε * ((Fintype.card I).choose k : ℝ))
    (hbudget : (m.choose k : ℝ) * ε < τ) :
    ∃ p : Profile I s a, ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S → w e (restrictProfile p e.val) < τ := by
  let : Nonempty (Profile I s a) := profile_nonempty_of_pos ha
  have htotal : mean (uniformWeight (Profile I s a))
        (fun p => ∑ e : Face k I, w e (restrictProfile p e.val)) ≤
      ε * ((Fintype.card I).choose k : ℝ) := by
    rw [mean_total_restrictProfile ha]
    exact havg
  obtain ⟨p, _, S, hS, hclean⟩ := Cleaning.exists_outcome_subset_of_expected_average
    (isProbabilityWeight_uniformWeight (V := Profile I s a))
    (fun p e => w e (restrictProfile p e.val)) (fun p e => hw e _)
    hkm hmn htotal hbudget
  exact ⟨p, S, hS, hclean⟩

/-- A small total local bad fraction yields a single global profile whose
restrictions avoid every bad profile on the selected `m` indices. -/
theorem exists_profile_subset_avoiding_bad_profiles
    (ha : ∀ j ∈ Finset.Icc 1 s, 0 < a j)
    (B : ∀ e : Face k I, Finset (Profile e.val s a))
    (hkm : k ≤ m) (hmn : m ≤ Fintype.card I) {ε : ℝ}
    (havg : (∑ e : Face k I, ProfileMass.fraction (B e)) ≤
      ε * ((Fintype.card I).choose k : ℝ))
    (hbudget : (m.choose k : ℝ) * ε < 1) :
    ∃ p : Profile I s a, ∃ S : Finset I, S.card = m ∧
      ∀ e : Face k I, e.val ⊆ S → restrictProfile p e.val ∉ B e := by
  obtain ⟨p, S, hS, hclean⟩ := exists_profile_subset_of_local_averages ha
    (fun e => indicator (B e))
    (by intro e q; unfold indicator; split_ifs <;> norm_num)
    hkm hmn (by simpa only [ProfileSampling.average_indicator] using havg) hbudget
  refine ⟨p, S, hS, ?_⟩
  intro e he hbad
  have h := hclean e he
  simp only [indicator, hbad, ite_true, lt_self_iff_false] at h

end SingletonTransfer.Regularity.ComplexPartition
