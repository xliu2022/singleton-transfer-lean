module

public import SingletonTransfer.Regularity.ComplexLabelEdits
public import SingletonTransfer.Regularity.FaceTestAmbientEdits

/-!
# Regular hierarchies after actual label changes

The changed proper-face labels bound the changed boundary, so its volume
does not need to be assumed separately. Combining that bound with actual
own-label edits preserves regularity on every face. For a regular initial
hierarchy, the existing counting theorem supplies all initial volumes.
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

/-- The total edit proportion on the selected proper subfaces. -/
def lowerLabelEditSum (η : ↥(completeFaces (I := I) s) → ℝ) (X : Finset I) : ℝ :=
  ∑ Y ∈ (Finset.univ.filter fun Y : ↥(completeFaces (I := I) s) =>
    Y.val ⊆ X ∧ Y.val.card < X.card), η Y

/-- The new boundary retains its old volume minus the actual lower-face budget. -/
theorem lowerDomain_volume_after_label_edits
    (P Q : Labeling V s a) (p : Profile I s a) (X : Finset I)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    {ρ : ℝ} (hvolume : ρ * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation P p) X).card) :
    (ρ - lowerLabelEditSum η X) * (Fintype.card (LocalVertices V X) : ℝ) ≤
      (lowerDomain (relation Q p) X).card := by
  have h := (abs_card_sub_card_le_symmDiff
    (lowerDomain (relation P p) X) (lowerDomain (relation Q p) X)).trans
      (lowerDomain_relation_edit_bound P Q p X η hedit)
  change |((lowerDomain (relation P p) X).card : ℝ) -
    (lowerDomain (relation Q p) X).card| ≤
      lowerLabelEditSum η X * Fintype.card (LocalVertices V X) at h
  have hu := (abs_le.mp h).2
  nlinarith

variable [LinearOrder I] [∀ i, Nonempty (V i)]

/-- Face edits alone supply both the new boundary volume and the regularity
loss; no new-boundary size or test representation is left as an input. -/
theorem regularOn_relation_of_small_label_edits
    (P Q : Labeling V s a) (p : Profile I s a)
    (X : ↥(completeFaces (I := I) s)) (hX : 2 ≤ X.val.card) (q : ℕ)
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    {d δ ε ρ : ℝ}
    (h : RegularOn (relation P p X.val) (lowerDomain (relation P p) X.val)
      (FacePartition.FaceTest q (⟨X.val, rfl⟩ : Face X.val.card I)) d δ)
    (hd : d ∈ Set.Icc (0 : ℝ) 1) (hδ : 0 ≤ δ) (hε : 0 < ε)
    (hvolume : ρ * (Fintype.card (LocalVertices V X.val) : ℝ) ≤
      (lowerDomain (relation P p) X.val).card)
    (hsmall : lowerLabelEditSum η X.val < ρ)
    (hbudget : δ + lowerLabelEditSum η X.val + η X ≤
      (ρ - lowerLabelEditSum η X.val) * ε ^ 2) :
    RegularOn (relation Q p X.val) (lowerDomain (relation Q p) X.val)
      (FacePartition.FaceTest q (⟨X.val, rfl⟩ : Face X.val.card I)) d ε := by
  have hnewvol := lowerDomain_volume_after_label_edits P Q p X.val η hedit hvolume
  have hnewpos : (0 : ℝ) < (lowerDomain (relation Q p) X.val).card :=
    (mul_pos (sub_pos.mpr hsmall) (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hnewvol
  have hnew : (lowerDomain (relation Q p) X.val).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hnewpos)
  have hsub : lowerDomain (relation Q p) X.val \ lowerDomain (relation P p) X.val ⊆
      lowerDomain (relation P p) X.val ∆ lowerDomain (relation Q p) X.val := by
    intro x hx
    exact Finset.mem_symmDiff.mpr (Or.inr (Finset.mem_sdiff.mp hx))
  have hboundary : (((lowerDomain (relation Q p) X.val) \
      (lowerDomain (relation P p) X.val)).card : ℝ) ≤
        lowerLabelEditSum η X.val * Fintype.card (LocalVertices V X.val) := by
    have hs : (((lowerDomain (relation Q p) X.val) \
        (lowerDomain (relation P p) X.val)).card : ℝ) ≤
          (lowerDomain (relation P p) X.val ∆ lowerDomain (relation Q p) X.val).card := by
      exact_mod_cast Finset.card_le_card hsub
    exact hs.trans (lowerDomain_relation_edit_bound P Q p X.val η hedit)
  exact regularOn_relation_of_label_and_boundary_edits P Q p X hX q h hd hδ hε
    hnew hnewvol hboundary (hedit X) (by simp : |d - d| ≤ (0 : ℝ))
    (by simpa only [add_zero] using hbudget)

/-- A complete regular hierarchy keeps its cell regularity under sufficiently
small actual label edits. Counting the initial hierarchy supplies every
boundary-volume premise used in the proof. -/
theorem regularCells_of_small_label_edits
    (P Q : Labeling V s a) (q : Finset I → ℕ) (δ ε : ℕ → ℝ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j)
    (hq : ∀ X : Finset I, 2 ≤ X.card → X.card ≤ s → 0 < q X)
    (hδ : ∀ j ∈ Finset.Icc 2 s, 0 ≤ δ j)
    (hε : ∀ j ∈ Finset.Icc 2 s, 0 < ε j) (hreg : RegularCells P q δ)
    {σ : ℝ} (hσ : σ < 1)
    (hcount : (∑ j ∈ Finset.Icc 2 s, ((Fintype.card I).choose j : ℝ) * δ j) ≤
      σ / Fintype.card (Profile I s a))
    (η : ↥(completeFaces (I := I) s) → ℝ)
    (hedit : ∀ Y, ((changedLabels (P.label Y) (Q.label Y)).card : ℝ) ≤
      η Y * Fintype.card (LocalVertices V Y.val))
    (hsmall : ∀ X : ↥(completeFaces (I := I) s), 2 ≤ X.val.card →
      lowerLabelEditSum η X.val < (1 - σ) / Fintype.card (Profile I s a))
    (hbudget : ∀ X : ↥(completeFaces (I := I) s), 2 ≤ X.val.card →
      δ X.val.card + lowerLabelEditSum η X.val + η X ≤
        ((1 - σ) / Fintype.card (Profile I s a) - lowerLabelEditSum η X.val) *
          (ε X.val.card) ^ 2) :
    RegularCells Q q ε := by
  intro p X hX hXs _hnew
  let X' : ↥(completeFaces (I := I) s) :=
    ⟨X, (mem_completeFaces s X).mpr ⟨by omega, hXs⟩⟩
  have hvol := lowerDomain_volume_of_regularCells P q δ ha1 ha hq hδ hreg hσ hcount p X
  have hρ : (0 : ℝ) < (1 - σ) / Fintype.card (Profile I s a) :=
    div_pos (sub_pos.mpr hσ) (Nat.cast_pos.mpr (card_profile_pos I s a ha1 ha))
  have hPpos : (0 : ℝ) < (lowerDomain (relation P p) X).card :=
    (mul_pos hρ (Nat.cast_pos.mpr Fintype.card_pos)).trans_le hvol
  have hP : (lowerDomain (relation P p) X).Nonempty :=
    Finset.card_pos.mp (Nat.cast_pos.mp hPpos)
  have hold := (regularOn_lowerDomain_iff_cliqueUnion (relation P p)
    (relation_coherent P p) hX (⟨X, rfl⟩ : Face X.card I)
    (relation P p X) ((a X.card : ℝ)⁻¹) (δ X.card)).mpr (hreg p X hX hXs hP)
  have hnew := regularOn_relation_of_small_label_edits P Q p X' hX (q X) η hedit
    hold (reciprocal_mem_unit_interval (ha X.card (Finset.mem_Icc.mpr ⟨hX, hXs⟩)))
    (hδ X.card (Finset.mem_Icc.mpr ⟨hX, hXs⟩))
    (hε X.card (Finset.mem_Icc.mpr ⟨hX, hXs⟩)) hvol (hsmall X' hX) (hbudget X' hX)
  exact (regularOn_lowerDomain_iff_cliqueUnion (relation Q p)
    (relation_coherent Q p) hX (⟨X, rfl⟩ : Face X.card I)
    (relation Q p X) ((a X.card : ℝ)⁻¹) (ε X.card)).mp hnew

end SingletonTransfer.Regularity.ComplexPartition
