module

public import SingletonTransfer.Regularity.ComplexLabelEdits
public import SingletonTransfer.Regularity.EquitableProfileExtraction

/-!
# Balanced complete profiles after actual label edits

Profile volume balance is retained directly from the old counts and the
actual edited assignments. It need not be proved again from the output
regularity error. The same balance gives nonempty boundary cells and the
actual mass-to-profile estimates used in reduced extraction.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators symmDiff
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] {s : ℕ} {a : ℕ → ℕ}

/-- Every complete profile has the same nominal volume, up to relative error `σ`. -/
def BalancedProfiles (P : Labeling V s a) (σ : ℝ) : Prop :=
  ∀ p : Profile I s a,
    |((fiber P p).card : ℝ) -
        (Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)| ≤
      σ * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a))

theorem BalancedProfiles.bounds {P : Labeling V s a} {σ : ℝ}
    (h : BalancedProfiles P σ) (p : Profile I s a) :
    (1 - σ) * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) ≤
        (fiber P p).card ∧
      ((fiber P p).card : ℝ) ≤ (1 + σ) *
        ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) := by
  have hb := abs_le.mp (h p)
  constructor <;> nlinarith only [hb.1, hb.2]

/-- The profile balance loses at most the number of profiles times the
sum of the actual face-edit proportions. No output counting budget is used. -/
theorem BalancedProfiles.edit {P : Labeling V s a} {σ σ' : ℝ}
    (h : BalancedProfiles P σ) (Q : Labeling V s a)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    (hbudget : σ + (Fintype.card (Profile I s a) : ℝ) *
      (∑ Y : ↥(completeFaces (I := I) s), η Y) ≤ σ') : BalancedProfiles Q σ' := by
  classical
  intro p
  have hL : (0 : ℝ) < Fintype.card (Profile I s a) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hdiff := (abs_card_sub_card_le_symmDiff (fiber P p) (fiber Q p)).trans
    (fiber_edit_bound P Q p η hedit)
  have htri := abs_sub_le ((fiber Q p).card : ℝ) (fiber P p).card
    ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a))
  rw [abs_sub_comm ((fiber Q p).card : ℝ) (fiber P p).card] at htri
  calc
    _ ≤ (∑ Y : ↥(completeFaces (I := I) s), η Y) * Fintype.card (∀ i, V i) +
        σ * ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) :=
      htri.trans (add_le_add hdiff (h p))
    _ = (σ + (Fintype.card (Profile I s a) : ℝ) *
        (∑ Y : ↥(completeFaces (I := I) s), η Y)) *
          ((Fintype.card (∀ i, V i) : ℝ) / Fintype.card (Profile I s a)) := by
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hbudget
      (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))

variable [∀ i, Nonempty (V i)]

theorem BalancedProfiles.fiber_nonempty {P : Labeling V s a} {σ : ℝ}
    (h : BalancedProfiles P σ) (hσ : σ < 1) (p : Profile I s a) :
    (fiber P p).Nonempty := by
  have hL : (0 : ℝ) < Fintype.card (Profile I s a) :=
    Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨p⟩)
  have hpos : (0 : ℝ) < (fiber P p).card :=
    (mul_pos (sub_pos.mpr hσ)
      (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hL)).trans_le (h.bounds p).1
  exact Finset.card_pos.mp (Nat.cast_pos.mp hpos)

/-- Profile balance supplies every actual boundary colour, without exact rounding. -/
theorem BalancedProfiles.boundary_cells_full {P : Labeling V s a} {σ : ℝ}
    (h : BalancedProfiles P σ) (hσ : σ < 1) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) :
    (∀ c : Fin (a X.val.card),
      (relation P (Function.update p X c) X.val).Nonempty) ∧
      (Finset.univ.image (fun c : Fin (a X.val.card) =>
        relation P (Function.update p X c) X.val)).card = a X.val.card := by
  refine ⟨fun c => relation_update_nonempty_of_fiber_nonempty P p X c
    (h.fiber_nonempty hσ _), ?_⟩
  exact card_image_relation_update_of_fibers_nonempty P p X (h.fiber_nonempty hσ)

/-- A true exceptional assignment mass bounds the fraction of bad profiles. -/
theorem BalancedProfiles.bad_profile_fraction_le {P : Labeling V s a} {σ η : ℝ}
    (h : BalancedProfiles P σ) (hσ : σ < 1) (B : Finset (Profile I s a))
    (hmass : ((Finset.univ.filter fun x : ∀ i, V i => ofAssignment P x ∈ B).card : ℝ) ≤
      η * Fintype.card (∀ i, V i)) : ProfileMass.fraction B ≤ η / (1 - σ) := by
  have hlower : ∀ p : Profile I s a,
      (1 - σ) * ((Finset.univ : Finset (∀ i, V i)).card : ℝ) /
          Fintype.card (Profile I s a) ≤
        (ProfileMass.fiber (ofAssignment P) Finset.univ p).card := by
    intro p
    simpa only [profileMass_fiber_eq, Finset.card_univ, mul_div_assoc] using (h.bounds p).1
  have hm : ((ProfileMass.preimage (ofAssignment P) Finset.univ B).card : ℝ) ≤
      η * ((Finset.univ : Finset (∀ i, V i)).card : ℝ) := by
    rwa [profileMass_preimage_eq, Finset.card_univ]
  exact ProfileMass.fraction_le_of_mass_bound (ofAssignment P) Finset.univ B
    Finset.univ_nonempty hσ hlower hm

/-- Balanced edited profiles retain the manuscript's actual dense-profile
lower bound without asking the output regularity error to pay for counting. -/
theorem BalancedProfiles.retained_fraction_lower {P : Labeling V s a} {σ τ η D : ℝ}
    (h : BalancedProfiles P σ) (hσ0 : 0 ≤ σ) (hσ : σ < 1) (hτ : 0 ≤ τ)
    (E : Finset (∀ i, V i)) (regular : Profile I s a → Prop)
    (hdense : D * Fintype.card (∀ i, V i) ≤ (E.card : ℝ))
    (hmass : ((Finset.univ.filter fun x : ∀ i, V i =>
      ¬ regular (ofAssignment P x)).card : ℝ) ≤ η * Fintype.card (∀ i, V i)) :
    D - (σ + τ + (1 + σ) * (η / (1 - σ))) ≤
      ProfileMass.fraction
        (ProfileMass.retainedProfiles (ofAssignment P) Finset.univ E regular τ) := by
  classical
  have hbase := ProfileMass.density_le_retained_fraction (ofAssignment P)
    Finset.univ_nonempty (Finset.subset_univ E) regular hσ0 hτ (by
      intro p
      simpa only [profileMass_fiber_eq, Finset.card_univ, mul_div_assoc] using (h.bounds p).2)
  simp only [Finset.card_univ] at hbase
  have hb := h.bad_profile_fraction_le hσ (Finset.univ.filter fun p => ¬ regular p)
    (by simpa only [Finset.mem_filter, Finset.mem_univ, true_and] using hmass)
  have hscale := mul_le_mul_of_nonneg_left hb (by linarith : 0 ≤ 1 + σ)
  have hN : (0 : ℝ) < Fintype.card (∀ i, V i) := Nat.cast_pos.mpr Fintype.card_pos
  have hD : D ≤ (E.card : ℝ) / Fintype.card (∀ i, V i) :=
    (le_div_iff₀ hN).mpr hdense
  linarith

variable [LinearOrder I]

/-- The original counting budget gives the balance used before any edits. -/
theorem balancedProfiles_of_regularCells
    (P : Labeling V s a) (q : Finset I → ℕ) (δ : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hbudget : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a)) : BalancedProfiles P σ := by
  intro p
  have h := card_fiber_relative_bounds_of_regularCells P q δ ha1 ha hq hδ hreg
    hσ hbudget p
  apply abs_le.mpr
  constructor <;> nlinarith only [h.1, h.2]

end SingletonTransfer.Regularity.ComplexPartition
