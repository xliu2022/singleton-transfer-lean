module

public import SingletonTransfer.Regularity.ComplexProfileSampling

/-!
Finite checks cover a strict coordinate subset, a nontrivial label
permutation, complete-profile restriction, the empty face family, and
selection of one common global label profile together with actual indices.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Reduced.Sampling SingletonTransfer.WeightedKernel
open scoped BigOperators

namespace Phase17ProfileSamplingChecks

private theorem average_congr_fintype {T : Type} {F₁ F₂ : Fintype T}
    {g h : T → ℝ} (heq : ∀ x, g x = h x) :
    @average T F₁ g = @average T F₂ h := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  cases hF
  exact congrArg (@average T F₁) (funext heq)

private theorem card_congr_fintype {T : Type} {F₁ F₂ : Fintype T} :
    @Fintype.card T F₁ = @Fintype.card T F₂ :=
  congrArg (@Fintype.card T) (Subsingleton.elim _ _)

private theorem fraction_congr_fintype {T : Type} {F₁ F₂ : Fintype T}
    (B : Finset T) : @ProfileMass.fraction T F₁ B = @ProfileMass.fraction T F₂ B :=
  congrArg (fun F => @ProfileMass.fraction T F B) (Subsingleton.elim _ _)

def selected : Finset (Fin 3) := {0, 2}

-- 1. Two prescribed binary coordinates occur with probability 1/4,
-- even though a third independently chosen coordinate is discarded.
example : average (fun x : Fin 3 → Fin 2 =>
    indicator ({fun _ : selected => (0 : Fin 2)} :
      Finset (LocalVertices (fun _ : Fin 3 => Fin 2) selected))
      (LocalVertices.globalRestrict x selected)) = 1 / 4 := by
  have h : average (fun x : Fin 3 → Fin 2 =>
      indicator ({fun _ : selected => (0 : Fin 2)} :
        Finset (LocalVertices (fun _ : Fin 3 => Fin 2) selected))
        (LocalVertices.globalRestrict x selected)) =
      average (indicator ({fun _ : selected => (0 : Fin 2)} :
        Finset (LocalVertices (fun _ : Fin 3 => Fin 2) selected))) := by
    convert ProfileSampling.average_restrict (V := fun _ : Fin 3 => Fin 2) selected
      (indicator ({fun _ : selected => (0 : Fin 2)} :
        Finset (LocalVertices (fun _ : Fin 3 => Fin 2) selected))) using 1 <;>
      exact average_congr_fintype (fun _ => rfl)
  rw [h, ProfileSampling.average_indicator]
  norm_num [ProfileMass.fraction, Fintype.card_pi, selected]

def lastCoordinate : Unit ↪ Fin 2 where
  toFun _ := 1
  inj' := fun _ _ _ => Subsingleton.elim _ _

-- 2. Swapping the binary labels after restricting a coordinate is still uniform.
example : average (fun x : Fin 2 → Fin 2 =>
    indicator ({fun _ : Unit => (0 : Fin 2)} : Finset (Unit → Fin 2))
      (fun i => Equiv.swap (0 : Fin 2) 1 (x (lastCoordinate i)))) = 1 / 2 := by
  have h : average (fun x : Fin 2 → Fin 2 =>
      indicator ({fun _ : Unit => (0 : Fin 2)} : Finset (Unit → Fin 2))
        (fun i => Equiv.swap (0 : Fin 2) 1 (x (lastCoordinate i)))) =
      average (indicator ({fun _ : Unit => (0 : Fin 2)} : Finset (Unit → Fin 2))) := by
    convert ProfileSampling.average_reindex_equiv (V := fun _ : Fin 2 => Fin 2)
      lastCoordinate (fun _ => Equiv.swap (0 : Fin 2) 1)
      (indicator ({fun _ : Unit => (0 : Fin 2)} : Finset (Unit → Fin 2))) using 1 <;>
      exact average_congr_fintype (fun _ => rfl)
  rw [h, ProfileSampling.average_indicator]
  norm_num [ProfileMass.fraction, Fintype.card_pi]

def sizes (j : ℕ) : ℕ := if j = 1 then 1 else 2

def zeroProfile (I : Type) [Fintype I] (s : ℕ) : Profile I s sizes :=
  fun _ => ⟨0, by unfold sizes; split_ifs <;> norm_num⟩

private theorem sizes_pos (s : ℕ) : ∀ j ∈ Finset.Icc 1 s, 0 < sizes j := by
  intro j _
  unfold sizes
  split_ifs <;> norm_num

private theorem pair_fraction (e : Face 2 (Fin 3)) :
    ProfileMass.fraction ({zeroProfile e.val 2} : Finset (Profile e.val 2 sizes)) =
      1 / 2 := by
  have hc : Fintype.card (Profile e.val 2 sizes) = 2 := by
    have h := card_profile_from_two e.val 2 sizes (by norm_num [sizes])
    have h' : Fintype.card (Profile e.val 2 sizes) =
        ∏ j ∈ Finset.Icc 2 2, sizes j ^ (Fintype.card e.val).choose j := by
      convert h using 1
      exact card_congr_fintype
    exact h'.trans (by norm_num [sizes, e.property])
  simp [ProfileMass.fraction, hc]

-- 3. Each exact pair profile has probability 1/2 under the global labels.
example (e : Face 2 (Fin 3)) :
    average (fun p : Profile (Fin 3) 2 sizes =>
      indicator {zeroProfile e.val 2} (restrictProfile p e.val)) = 1 / 2 := by
  have h := average_restrictProfile_bad (sizes_pos 2) e.val {zeroProfile e.val 2}
  have h' := h.trans ((fraction_congr_fintype _).trans (pair_fraction e))
  convert h' using 1
  exact average_congr_fintype (fun _ => rfl)

-- 4. No selected faces means a unique empty profile, with probability one.
example : average (fun p : Profile (Fin 3) 0 sizes =>
    indicator {zeroProfile (∅ : Finset (Fin 3)) 0}
      (restrictProfile p (∅ : Finset (Fin 3)))) = 1 := by
  have hc : Fintype.card (Profile (∅ : Finset (Fin 3)) 0 sizes) = 1 := by
    have h := card_profile (∅ : Finset (Fin 3)) 0 sizes
    have h' : Fintype.card (Profile (∅ : Finset (Fin 3)) 0 sizes) =
        ∏ j ∈ Finset.Icc 1 0, sizes j ^
          (Fintype.card (∅ : Finset (Fin 3))).choose j := by
      convert h using 1
      exact card_congr_fintype
    exact h'.trans (by simp)
  have hf : ProfileMass.fraction
      ({zeroProfile (∅ : Finset (Fin 3)) 0} :
        Finset (Profile (∅ : Finset (Fin 3)) 0 sizes)) = 1 := by
    simp [ProfileMass.fraction, hc]
  have h := average_restrictProfile_bad (sizes_pos 0) (∅ : Finset (Fin 3))
    {zeroProfile (∅ : Finset (Fin 3)) 0}
  have h' := h.trans ((fraction_congr_fintype _).trans hf)
  convert h' using 1
  exact average_congr_fintype (fun _ => rfl)

-- 5. One common global label profile and an actual pair avoid the bad local label.
example : ∃ p : Profile (Fin 3) 2 sizes, ∃ S : Finset (Fin 3), S.card = 2 ∧
    ∀ e : Face 2 (Fin 3), e.val ⊆ S → restrictProfile p e.val ≠ zeroProfile e.val 2 := by
  have h := exists_profile_subset_avoiding_bad_profiles (sizes_pos 2)
    (fun e : Face 2 (Fin 3) => {zeroProfile e.val 2})
    (m := 2) (by omega) (by norm_num) (ε := 1 / 2) (by
      calc
        _ = ∑ _e : Face 2 (Fin 3), (1 / 2 : ℝ) := by
          apply Finset.sum_congr rfl
          intro e _
          exact (fraction_congr_fintype _).trans (pair_fraction e)
        _ ≤ _ := by norm_num [Face.card]) (by norm_num)
  simpa only [Finset.mem_singleton] using h

end Phase17ProfileSamplingChecks
