module

public import SingletonTransfer.Regularity.ExceptionalEnergyRebalance
public import SingletonTransfer.Regularity.SelectedCoarseRebalance
public import SingletonTransfer.Regularity.CoarseRebalanceParameters
public import SingletonTransfer.Regularity.WeakCellExceptionBudget

/-!
# Face-colour rebalancing with a fixed energy tolerance

The energy tolerance is explicitly `ν / (c + 1)` and depends only on the
number of colours and the desired edit budget. The source regularity
parameter is chosen before the fine-label bound, and the small-cell
threshold precedes the face-test count and index type.

This uses the numerical budgets and concentration thresholds from
`CoarseRebalanceParameters`, whose conclusions do not depend on its
existential energy tolerance. Supplying the fixed tolerance to the actual
exceptional-cell construction yields the same global recolouring and
preserves all points outside the regular large fine cells.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open FacePartition WeightedKernel Reduced.Sampling

universe u v w z

attribute [local instance] Classical.propDecidable

/-- Weak fine-cell regularity and an energy increment bounded by the fixed
quantity `(ν / (c + 1)) ^ 2` produce one coarse-regular recolouring. The
source tolerance precedes the fine-label bound, and the fine-volume
threshold precedes the face-test count. -/
theorem exists_weak_face_colour_rebalance_fixed_energy
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ L : ℕ, ∃ ρfine : ℝ, 0 < ρfine ∧
        ∀ (s : ℕ) (I : Type u) [Fintype I] [LinearOrder I],
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (e : Face k I) (A : Type w) (B : Type z) [Fintype A] [Fintype B]
                (coarse : LocalVertices V e.val → A) (fine : LocalVertices V e.val → B)
                (parent : B → A),
                (∀ x, coarse x = parent (fine x)) → Fintype.card B ≤ L →
                (∀ α, (labelCell coarse α).Nonempty →
                  ρcoarse * (n : ℝ) ^ k ≤ (labelCell coarse α).card) →
                (∀ β, FaceTest 1 e (labelCell fine β)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                      (indicator (labelCell f j)) -
                    partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                      (indicator (labelCell f j)) ≤ (ν / ((c : ℝ) + 1)) ^ 2) →
                  let good := regularLargeLabelCells fine f (fun _ => FaceTest s e) δ ρfine (n ^ k)
                  ∃ g : LocalVertices V e.val → Fin c,
                    (∀ x, fine x ∉ good → g x = f x) ∧
                    (∀ α, (labelCell coarse α).Nonempty → ∀ j,
                      RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
                        (relativeDensity (labelCell f j) (labelCell coarse α)) γ) ∧
                    ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  let ε : ℝ := ν / ((c : ℝ) + 1)
  have hc1 : 0 < (c : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hν hc1
  have hεid : ε * ((c : ℝ) + 1) = ν := div_mul_cancel₀ _ hc1.ne'
  have hεbudget : (c : ℝ) / 2 * ε ≤ ν / 2 := by
    nlinarith only [hεid, hε]
  obtain ⟨δ, θ, _εold, hδ, hθ, _hεold, _hθδ, _hεbudget, hparams⟩ :=
    exists_coarse_rebalance_face_parameters.{u, v} c k hc hk hγ hν hρcoarse
  refine ⟨δ, hδ, ?_⟩
  intro L
  obtain ⟨ρfine, hρfine, _hsmall, horders⟩ := hparams L
  refine ⟨ρfine, hρfine, ?_⟩
  intro s I instI instOrder
  obtain ⟨N, hN, horder⟩ := horders s I
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize e A B instA instB coarse fine parent hrefine hlabels
    hvolume hfineTest f hbad hgap
  obtain ⟨⟨_hroundCount, hroundEdit, hbudget⟩, hconcentration⟩ := horder n hn
  have hnpos : 0 < n := hN.trans_le hn
  have hcardX : Fintype.card (LocalVertices V e.val) = n ^ k := by
    simpa only [e.property] using LocalVertices.card_eq_pow hsize e.val
  let : Nonempty (LocalVertices V e.val) := Fintype.card_pos_iff.mp
    (by rw [hcardX]; exact pow_pos hnpos _)
  let good := regularLargeLabelCells fine f (fun _ => FaceTest s e) δ ρfine (n ^ k)
  have hgood (β : B) (hβ : β ∈ good) :
      ρfine * (n : ℝ) ^ k ≤ (labelCell fine β).card ∧
      ∀ j, RegularOn (labelCell f j) (labelCell fine β) (FaceTest s e)
        (relativeDensity (labelCell f j) (labelCell fine β)) δ := by
    simpa only [good, mem_regularLargeLabelCells, Nat.cast_pow] using hβ
  have hbadGlobal : ((Finset.univ.filter (fun x => fine x ∉ good)).card : ℝ) ≤
      ((c : ℝ) * δ + (L : ℝ) * ρfine) * (n : ℝ) ^ k := by
    have hbad' (j : Fin c) :
        ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
          δ * (n ^ k : ℕ) := by
      simpa only [Nat.cast_pow] using hbad j
    simpa only [good, Nat.cast_pow] using
      card_outside_regularLargeLabelCells_le fine f (fun _ => FaceTest s e)
        (N := n ^ k) hδ.le hρfine.le hlabels hbad'
  have hfailure (β : B) (hβ : β ∈ good) (j : Fin c)
      (hj : (labelCell f j ∩ labelCell fine β).Nonempty) :
      2 * (c : ℝ) * ((faceTestFamily (V := V) s e).card + 1) *
        Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
          (labelCell f j ∩ labelCell fine β).card) < 1 := by
    have h := hconcentration V (fun i => (hsize i).le) e
      (labelCell f j ∩ labelCell fine β) (labelCell fine β)
      Finset.inter_subset_right (hgood β hβ).1
    exact h.2.2 hj
  have hcoarseBudget (α : A) (hα : (labelCell coarse α).Nonempty) :
      ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
        (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card +
          ((labelCell coarse α).filter (fun x => fine x ∉ good)).card ≤
            γ ^ 2 * (labelCell coarse α).card := by
    have hcount : ((Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card : ℝ) ≤ L :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans hlabels)
    have hbadLocal : (((labelCell coarse α).filter (fun x => fine x ∉ good)).card : ℝ) ≤
        ((c : ℝ) * δ + (L : ℝ) * ρfine) * (n : ℝ) ^ k := by
      refine le_trans ?_ hbadGlobal
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    have hb := hbudget (labelCell coarse α).card (hvolume α hα)
    linarith
  obtain ⟨g, hkeep, hregular, hedit⟩ :=
    exists_exceptional_energy_stable_colour_rebalance_regular
      coarse fine parent hrefine good f hc
      (fun _ => FaceTest s e) (fun _ => FaceTest s e)
      (fun _ => faceTestFamily (V := V) s e)
      (by intro β _ S hS _; exact (mem_faceTestFamily s e S).mpr hS)
      (by intro α S hS _ β _ _; exact hS.inter_one hk e (hfineTest β))
      hθ.le hδ.le hγ (fun β hβ => (hgood β hβ).2) hfailure
      (fun _ => ε) (fun _ => hε.le) hgap hcoarseBudget
  refine ⟨g, hkeep, hregular, ?_⟩
  have hedit' : ((changedLabels f g).card : ℝ) ≤
      (n : ℝ) ^ k / 2 * ((c : ℝ) * ε) + (c / 2 : ℝ) * Fintype.card B := by
    simpa only [hcardX, Nat.cast_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hedit
  have hfirst : ((c : ℝ) / 2 * ε) * (n : ℝ) ^ k ≤ ν / 2 * (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right hεbudget (pow_nonneg (Nat.cast_nonneg _) _)
  have hsecond : (c / 2 : ℝ) * Fintype.card B ≤ (c : ℝ) * L / 2 := by
    calc
      _ ≤ (c / 2 : ℝ) * L :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlabels) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (n : ℝ) ^ k / 2 * ((c : ℝ) * ε) + (c / 2 : ℝ) * Fintype.card B := hedit'
    _ = ((c : ℝ) / 2 * ε) * (n : ℝ) ^ k + (c / 2 : ℝ) * Fintype.card B := by ring
    _ ≤ ν / 2 * (n : ℝ) ^ k + (c : ℝ) * L / 2 := add_le_add hfirst hsecond
    _ ≤ ν / 2 * (n : ℝ) ^ k + ν * (n : ℝ) ^ k / 2 := add_le_add le_rfl hroundEdit
    _ = _ := by ring

/-- If the actual coarse ambients are themselves permitted tests, the
same recolouring is regular at its own new coarse densities with error
`2 * γ`. The explicit energy tolerance, parameter order, and actual edit
bound are preserved. -/
theorem exists_weak_face_colour_rebalance_fixed_energy_actual
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ L : ℕ, ∃ ρfine : ℝ, 0 < ρfine ∧
        ∀ (s : ℕ) (I : Type u) [Fintype I] [LinearOrder I],
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (e : Face k I) (A : Type w) (B : Type z) [Fintype A] [Fintype B]
                (coarse : LocalVertices V e.val → A) (fine : LocalVertices V e.val → B)
                (parent : B → A),
                (∀ x, coarse x = parent (fine x)) → Fintype.card B ≤ L →
                (∀ α, (labelCell coarse α).Nonempty →
                  ρcoarse * (n : ℝ) ^ k ≤ (labelCell coarse α).card) →
                (∀ β, FaceTest 1 e (labelCell fine β)) →
                (∀ α, (labelCell coarse α).Nonempty → FaceTest s e (labelCell coarse α)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                      (indicator (labelCell f j)) -
                    partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                      (indicator (labelCell f j)) ≤ (ν / ((c : ℝ) + 1)) ^ 2) →
                  let good := regularLargeLabelCells fine f (fun _ => FaceTest s e) δ ρfine (n ^ k)
                  ∃ g : LocalVertices V e.val → Fin c,
                    (∀ x, fine x ∉ good → g x = f x) ∧
                    (∀ α, (labelCell coarse α).Nonempty → ∀ j,
                      RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
                        (relativeDensity (labelCell g j) (labelCell coarse α)) (2 * γ)) ∧
                    ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  obtain ⟨δ, hδ, hparams⟩ :=
    exists_weak_face_colour_rebalance_fixed_energy.{u, v, w, z} c k hc hk hγ hν hρcoarse
  refine ⟨δ, hδ, ?_⟩
  intro L
  obtain ⟨ρfine, hρfine, horders⟩ := hparams L
  refine ⟨ρfine, hρfine, ?_⟩
  intro s I instI instOrder
  obtain ⟨N, hN, hfinal⟩ := horders s I
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize e A B instA instB coarse fine parent hrefine hlabels
    hvolume hfineTest hcoarseTest f hbad hgap
  obtain ⟨g, hkeep, hregular, hedit⟩ := hfinal n hn V hsize e A B
    coarse fine parent hrefine hlabels hvolume hfineTest f hbad hgap
  exact ⟨g, hkeep,
    fun α hα j => (hregular α hα j).recenter (hcoarseTest α hα) hγ.le hγ1, hedit⟩

/-- The fixed-energy construction restricted to selected coarse cells.
Only selected nonempty cells need the coarse-volume lower bound. The
same global recolouring retains all exceptional fine points and obeys the
same actual edit budget, with no volume hypothesis on other coarse cells. -/
theorem exists_weak_face_colour_rebalance_fixed_energy_on_coarse_cells
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ L : ℕ, ∃ ρfine : ℝ, 0 < ρfine ∧
        ∀ (s : ℕ) (I : Type u) [Fintype I] [LinearOrder I],
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (e : Face k I) (A : Type w) (B : Type z) [Fintype A] [Fintype B]
                (coarse : LocalVertices V e.val → A) (fine : LocalVertices V e.val → B)
                (parent : B → A) (selected : A → Prop),
                (∀ x, coarse x = parent (fine x)) → Fintype.card B ≤ L →
                (∀ α, selected α → (labelCell coarse α).Nonempty →
                  ρcoarse * (n : ℝ) ^ k ≤ (labelCell coarse α).card) →
                (∀ β, FaceTest 1 e (labelCell fine β)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                      (indicator (labelCell f j)) -
                    partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                      (indicator (labelCell f j)) ≤ (ν / ((c : ℝ) + 1)) ^ 2) →
                  let good := regularLargeLabelCells fine f (fun _ => FaceTest s e) δ ρfine (n ^ k)
                  ∃ g : LocalVertices V e.val → Fin c,
                    (∀ x, fine x ∉ good → g x = f x) ∧
                    (∀ α, selected α → (labelCell coarse α).Nonempty → ∀ j,
                      RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
                        (relativeDensity (labelCell f j) (labelCell coarse α)) γ) ∧
                    ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  let ε : ℝ := ν / ((c : ℝ) + 1)
  have hc1 : 0 < (c : ℝ) + 1 := by positivity
  have hε : 0 < ε := div_pos hν hc1
  have hεid : ε * ((c : ℝ) + 1) = ν := div_mul_cancel₀ _ hc1.ne'
  have hεbudget : (c : ℝ) / 2 * ε ≤ ν / 2 := by
    nlinarith only [hεid, hε]
  obtain ⟨δ, θ, _εold, hδ, hθ, _hεold, _hθδ, _hεbudget, hparams⟩ :=
    exists_coarse_rebalance_face_parameters.{u, v} c k hc hk hγ hν hρcoarse
  refine ⟨δ, hδ, ?_⟩
  intro L
  obtain ⟨ρfine, hρfine, _hsmall, horders⟩ := hparams L
  refine ⟨ρfine, hρfine, ?_⟩
  intro s I instI instOrder
  obtain ⟨N, hN, horder⟩ := horders s I
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize e A B instA instB coarse fine parent selected hrefine hlabels
    hvolume hfineTest f hbad hgap
  obtain ⟨⟨_hroundCount, hroundEdit, hbudget⟩, hconcentration⟩ := horder n hn
  have hnpos : 0 < n := hN.trans_le hn
  have hcardX : Fintype.card (LocalVertices V e.val) = n ^ k := by
    simpa only [e.property] using LocalVertices.card_eq_pow hsize e.val
  let : Nonempty (LocalVertices V e.val) := Fintype.card_pos_iff.mp
    (by rw [hcardX]; exact pow_pos hnpos _)
  let good := regularLargeLabelCells fine f (fun _ => FaceTest s e) δ ρfine (n ^ k)
  have hgood (β : B) (hβ : β ∈ good) :
      ρfine * (n : ℝ) ^ k ≤ (labelCell fine β).card ∧
      ∀ j, RegularOn (labelCell f j) (labelCell fine β) (FaceTest s e)
        (relativeDensity (labelCell f j) (labelCell fine β)) δ := by
    simpa only [good, mem_regularLargeLabelCells, Nat.cast_pow] using hβ
  have hbadGlobal : ((Finset.univ.filter (fun x => fine x ∉ good)).card : ℝ) ≤
      ((c : ℝ) * δ + (L : ℝ) * ρfine) * (n : ℝ) ^ k := by
    have hbad' (j : Fin c) :
        ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
          δ * (n ^ k : ℕ) := by
      simpa only [Nat.cast_pow] using hbad j
    simpa only [good, Nat.cast_pow] using
      card_outside_regularLargeLabelCells_le fine f (fun _ => FaceTest s e)
        (N := n ^ k) hδ.le hρfine.le hlabels hbad'
  have hfailure (β : B) (hβ : β ∈ good) (j : Fin c)
      (hj : (labelCell f j ∩ labelCell fine β).Nonempty) :
      2 * (c : ℝ) * ((faceTestFamily (V := V) s e).card + 1) *
        Real.exp (-2 * (θ * (labelCell fine β).card) ^ 2 /
          (labelCell f j ∩ labelCell fine β).card) < 1 := by
    have h := hconcentration V (fun i => (hsize i).le) e
      (labelCell f j ∩ labelCell fine β) (labelCell fine β)
      Finset.inter_subset_right (hgood β hβ).1
    exact h.2.2 hj
  have hcoarseBudget (α : A) (hselected : selected α)
      (hα : (labelCell coarse α).Nonempty) :
      ((c : ℝ) * ((c : ℝ) + 1) * θ + (c : ℝ) * δ) * (labelCell coarse α).card +
        (Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card +
          ((labelCell coarse α).filter (fun x => fine x ∉ good)).card ≤
            γ ^ 2 * (labelCell coarse α).card := by
    have hcount : ((Finset.univ.filter (fun β => parent β = α ∧ β ∈ good)).card : ℝ) ≤ L :=
      Nat.cast_le.mpr ((Finset.card_le_univ _).trans hlabels)
    have hbadLocal : (((labelCell coarse α).filter (fun x => fine x ∉ good)).card : ℝ) ≤
        ((c : ℝ) * δ + (L : ℝ) * ρfine) * (n : ℝ) ^ k := by
      refine le_trans ?_ hbadGlobal
      apply Nat.cast_le.mpr
      apply Finset.card_le_card
      intro x hx
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ x, (Finset.mem_filter.mp hx).2⟩
    have hb := hbudget (labelCell coarse α).card (hvolume α hselected hα)
    linarith
  obtain ⟨g, hkeep, hregular, hedit⟩ :=
    exists_selected_energy_colour_rebalance_regular
      coarse fine parent hrefine good selected f hc
      (fun _ => FaceTest s e) (fun _ => FaceTest s e)
      (fun _ => faceTestFamily (V := V) s e)
      (by intro β _ S hS _; exact (mem_faceTestFamily s e S).mpr hS)
      (by intro α S hS _ β _ _; exact hS.inter_one hk e (hfineTest β))
      hθ.le hδ.le hγ (fun β hβ => (hgood β hβ).2) hfailure
      (fun _ => ε) (fun _ => hε.le) hgap hcoarseBudget
  refine ⟨g, hkeep, hregular, ?_⟩
  have hedit' : ((changedLabels f g).card : ℝ) ≤
      (n : ℝ) ^ k / 2 * ((c : ℝ) * ε) + (c / 2 : ℝ) * Fintype.card B := by
    simpa only [hcardX, Nat.cast_pow, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul] using hedit
  have hfirst : ((c : ℝ) / 2 * ε) * (n : ℝ) ^ k ≤ ν / 2 * (n : ℝ) ^ k :=
    mul_le_mul_of_nonneg_right hεbudget (pow_nonneg (Nat.cast_nonneg _) _)
  have hsecond : (c / 2 : ℝ) * Fintype.card B ≤ (c : ℝ) * L / 2 := by
    calc
      _ ≤ (c / 2 : ℝ) * L :=
        mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlabels) (by positivity)
      _ = _ := by ring
  calc
    _ ≤ (n : ℝ) ^ k / 2 * ((c : ℝ) * ε) + (c / 2 : ℝ) * Fintype.card B := hedit'
    _ = ((c : ℝ) / 2 * ε) * (n : ℝ) ^ k + (c / 2 : ℝ) * Fintype.card B := by ring
    _ ≤ ν / 2 * (n : ℝ) ^ k + (c : ℝ) * L / 2 := add_le_add hfirst hsecond
    _ ≤ ν / 2 * (n : ℝ) ^ k + ν * (n : ℝ) ^ k / 2 := add_le_add le_rfl hroundEdit
    _ = _ := by ring

end SingletonTransfer.Regularity
