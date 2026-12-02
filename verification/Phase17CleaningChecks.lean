module

public import SingletonTransfer.Regularity.EquitableProfileCleaning
public import SingletonTransfer.Regularity.ComplexProfileRestriction

/-!
One completely bad constituent and two clean ones satisfy the total
bad-volume budget. The checks select two actual indices avoiding the bad
face through both cleaning interfaces, and apply the retained-density
loss theorem to the full local relation with no exceptional profiles.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition
open SingletonTransfer.Regularity.PartiteComplex

namespace Phase17CleaningChecks

def badFace : Face 2 (Fin 3) := ⟨{0, 1}, by decide⟩

attribute [local instance] Classical.propDecidable
local instance : DecidableEq (Fin 2) := fun x y => Classical.propDecidable (x = y)
local instance : DecidableEq (Fin 3) := fun x y => Classical.propDecidable (x = y)
local instance (X : Finset (Fin 3)) : DecidableEq X :=
  fun x y => Classical.propDecidable (x = y)

def fullLabels : Labeling (fun _ : Fin 3 => Fin 2) 2 (fun _ => 1) where
  label _ _ := 0

theorem full_relation (e : Face 2 (Fin 3))
    (p : Profile e.val 2 (fun _ => 1)) (X : Finset e.val) :
    relation (fullLabels.restrict e.val) p X = Finset.univ := by
  ext x
  simp only [mem_relation, Finset.mem_univ, iff_true]
  intro Y _
  exact Subsingleton.elim _ _

theorem full_lower (e : Face 2 (Fin 3))
    (p : Profile e.val 2 (fun _ => 1)) (X : Finset e.val) :
    lowerDomain (relation (fullLabels.restrict e.val) p) X = Finset.univ := by
  ext x
  simp only [mem_lowerDomain, Finset.mem_univ, iff_true]
  intro Y _ _ _
  rw [full_relation]
  exact Finset.mem_univ _

theorem full_regularCells (e : Face 2 (Fin 3)) :
    RegularCells (fullLabels.restrict e.val) (fun _ => 1) (fun _ => 1 / 4) := by
  intro p X _ _ _
  rw [full_relation, full_lower]
  intro B _ _ hlarge
  have hN : (0 : ℝ) < Fintype.card (LocalVertices (fun _ : e.val => Fin 2) X) :=
    Nat.cast_pos.mpr Fintype.card_pos
  have hB : (0 : ℝ) < B.card := by
    simp only [Finset.card_univ] at hlarge
    linarith
  norm_num [relativeDensity, ne_of_gt hB]

def badProfiles (e : Face 2 (Fin 3)) : Finset (Profile e.val 2 (fun _ => 1)) :=
  if e = badFace then Finset.univ else ∅

def badVolume (e : Face 2 (Fin 3)) : ℝ := if e = badFace then 1 else 0

theorem bad_mass (e : Face 2 (Fin 3)) :
    ((Finset.univ.filter fun x : LocalVertices (fun _ : Fin 3 => Fin 2) e.val =>
      ofAssignment (fullLabels.restrict e.val) x ∈ badProfiles e).card : ℝ) ≤
        badVolume e * Fintype.card (LocalVertices (fun _ : Fin 3 => Fin 2) e.val) := by
  by_cases he : e = badFace
  · subst e
    simp only [badProfiles, ite_true, Finset.mem_univ, Finset.filter_true,
      Finset.card_univ, badVolume, one_mul, le_refl]
  · simp only [badProfiles, he, ite_false, Finset.notMem_empty, Finset.filter_false,
      Finset.card_empty, Nat.cast_zero, badVolume, zero_mul, le_refl]

theorem total_bad_volume : (∑ e : Face 2 (Fin 3), badVolume e) = 1 := by
  simp [badVolume]

private theorem filter_count_le_transport {T : Type} {F₁ F₂ G₁ G₂ : Fintype T}
    {p : T → Prop} {D₁ D₂ : DecidablePred p} {η : ℝ}
    (h : ((@Finset.filter T p D₁ (@Finset.univ T F₁)).card : ℝ) ≤
      η * @Fintype.card T G₁) :
    ((@Finset.filter T p D₂ (@Finset.univ T F₂)).card : ℝ) ≤
      η * @Fintype.card T G₂ := by
  have hF : F₁ = F₂ := Subsingleton.elim _ _
  have hG : G₁ = G₂ := Subsingleton.elim _ _
  have hD : D₁ = D₂ := Subsingleton.elim _ _
  cases hF
  cases hG
  cases hD
  exact h

-- 1. A whole bad face is permitted; total mass selects a clean actual two-set.
example : ∃ p : Profile (Fin 3) 2 (fun _ => 1), ∃ S : Finset (Fin 3),
    S.card = 2 ∧ ¬ badFace.val ⊆ S ∧
      ∀ e : Face 2 (Fin 3), e.val ⊆ S →
        (fiber (fullLabels.restrict e.val) (restrictProfile p e.val)).Nonempty ∧
          restrictProfile p e.val ∉ badProfiles e := by
  have htotal : (∑ e : Face 2 (Fin 3), badVolume e) ≤
      (1 / 3 : ℝ) * ((Fintype.card (Fin 3)).choose 2 : ℝ) := by
    rw [total_bad_volume]
    norm_num
  obtain ⟨p, S, hS, hgood⟩ := exists_clean_profile_subset_of_regularCells
    (k := 2) (m := 2) fullLabels (fun _ _ => 1) (fun _ => 1 / 4)
    rfl (by intro j hj; norm_num) (by intro e X hX hXs; norm_num)
    (by intro j hj; norm_num) full_regularCells
    (σ := (1 / 2 : ℝ)) (β := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    badProfiles badVolume (fun e => filter_count_le_transport
      (T := LocalVertices (fun _ : Fin 3 => Fin 2) e.val)
      (p := fun x => ofAssignment (fullLabels.restrict e.val) x ∈ badProfiles e)
      (η := badVolume e) (bad_mass e)) htotal (by decide) (by norm_num) (by norm_num)
  refine ⟨p, S, hS, ?_, hgood⟩
  intro hbad
  have hnot := (hgood badFace hbad).2
  apply hnot
  rw [badProfiles, ite_eq_left rfl]
  exact Finset.mem_univ _

theorem local_profile_card (e : Face 2 (Fin 3)) :
    Fintype.card (Profile e.val 2 (fun _ => 1)) = 1 := Fintype.card_unique

theorem local_budget (e : Face 2 (Fin 3)) :
    (∑ j ∈ Finset.Icc 2 2, ((Fintype.card e.val).choose j : ℝ) * (1 / 4)) ≤
      (1 / 2 : ℝ) / Fintype.card (Profile e.val 2 (fun _ => 1)) := by
  rw [local_profile_card, Fintype.card_coe, e.property]
  norm_num

-- 2. The full local edge relation and no bad profiles give a retained-density bound.
example : (1 / 4 : ℝ) ≤ ProfileMass.fraction
    (ProfileMass.retainedProfiles (ofAssignment (fullLabels.restrict badFace.val))
      Finset.univ Finset.univ (fun _ => True) (1 / 4)) := by
  have h := retained_fraction_lower_of_regularCells
    (fullLabels.restrict badFace.val) (fun _ => 1) (fun _ => 1 / 4)
    rfl (by intro j hj; norm_num) (by intro X hX hXs; norm_num)
    (by intro j hj; norm_num) (full_regularCells badFace)
    (σ := (1 / 2 : ℝ)) (τ := (1 / 4 : ℝ)) (η := (0 : ℝ)) (D := (1 : ℝ))
    (by norm_num) (by norm_num) (by norm_num) (local_budget badFace)
    Finset.univ (fun _ => True) (by simp) (by simp)
  norm_num at h
  exact h

theorem local_assignment_card (e : Face 2 (Fin 3)) :
    Fintype.card (LocalVertices (fun _ : Fin 3 => Fin 2) e.val) = 4 := by
  simp [LocalVertices, e.property]

-- 3. The equal-cluster interface uses the actual total bad count, exactly four.
example : ∃ p : Profile (Fin 3) 2 (fun _ => 1), ∃ S : Finset (Fin 3),
    S.card = 2 ∧ ¬ badFace.val ⊆ S ∧
      ∀ e : Face 2 (Fin 3), e.val ⊆ S →
        (fiber (fullLabels.restrict e.val) (restrictProfile p e.val)).Nonempty ∧
          restrictProfile p e.val ∉ badProfiles e := by
  obtain ⟨p, S, hS, hgood⟩ := exists_clean_profile_subset_of_total_bad_count
    (k := 2) (m := 2) fullLabels (fun _ _ => 1) (fun _ => 1 / 4)
    rfl (by intro j hj; norm_num) (by intro e X hX hXs; norm_num)
    (by intro j hj; norm_num) full_regularCells
    (σ := (1 / 2 : ℝ)) (β := (1 / 3 : ℝ)) (by norm_num) (by norm_num)
    badProfiles 2 (by decide) (by intro i; exact Fintype.card_fin 2)
    (by
      calc
        _ = ∑ e : Face 2 (Fin 3), if e = badFace then (4 : ℝ) else 0 := by
          apply Finset.sum_congr rfl
          intro e _
          by_cases he : e = badFace
          · subst e
            simp only [badProfiles, ite_true, Finset.mem_univ, Finset.filter_true,
              Finset.card_univ]
            have hN := local_assignment_card badFace
            rw [Fintype.card_eq_nat_card] at hN ⊢
            exact_mod_cast hN
          · simp only [badProfiles, he, ite_false, Finset.notMem_empty,
              Finset.filter_false, Finset.card_empty, Nat.cast_zero]
        _ = 4 := by simp
        _ ≤ _ := by norm_num)
    (by decide) (by norm_num) (by norm_num)
  refine ⟨p, S, hS, ?_, hgood⟩
  intro hbad
  apply (hgood badFace hbad).2
  rw [badProfiles, ite_eq_left rfl]
  exact Finset.mem_univ _

end Phase17CleaningChecks
