module

public import SingletonTransfer.Regularity.FixedEnergyFaceRebalance
public import SingletonTransfer.Regularity.CardinalUniformFaceSplit

/-!
# Actual source rebalancing with numerical index bounds

The source tolerance is chosen before the fine-label bound, test count,
and numerical index bound. The concentration cutoff then works for every
actual index type of that bounded cardinality. This permits an actual
source-or-energy-increment step with a uniform size cutoff.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open FacePartition WeightedKernel Reduced.Sampling

universe u v w z

attribute [local instance] Classical.propDecidable

/-- The actual recolouring has a cutoff preceding the index type.
Its fixed energy tolerance depends only on the requested edit budget and
number of colours, while source tolerance precedes all later size bounds. -/
theorem exists_cardinal_uniform_weak_face_colour_rebalance
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ L : ℕ, ∃ ρfine : ℝ, 0 < ρfine ∧
        ∀ s t : ℕ, ∃ N : ℕ, 0 < N ∧
          ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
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
    exists_coarse_rebalance_parameters c k hk hγ hν hρcoarse
  refine ⟨δ, hδ, ?_⟩
  intro L
  obtain ⟨ρfine, hρfine, _hsmall, Nbudget, hNbudget, hbudgets⟩ := hparams L
  refine ⟨ρfine, hρfine, ?_⟩
  intro s t
  obtain ⟨Nsplit, hsplit⟩ := RandomSplit.exists_cardinal_uniform_face_split_budget.{u, v}
    k c s t hk hc hθ hρfine
  let N := max Nbudget Nsplit
  have hN : 0 < N := hNbudget.trans_le (Nat.le_max_left _ _)
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV hsize e A B instA instB coarse fine parent
    hrefine hlabels hvolume hfineTest f hbad hgap
  obtain ⟨_hroundCount, hroundEdit, hbudget⟩ :=
    hbudgets n ((Nat.le_max_left _ _).trans hn)
  have hconcentration := hsplit I hI n ((Nat.le_max_right _ _).trans hn)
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

/-- The same actual recolouring is centered at its own coarse-cell
densities. The numerical cutoff precedes the actual index type, and the
fixed energy tolerance remains independent of the coarse alphabet. -/
theorem exists_cardinal_uniform_face_colour_rebalance_actual
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρ : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρ : 0 < ρ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ L s t : ℕ,
      ∃ N : ℕ, 0 < N ∧
        ∀ (I : Type u) [Fintype I] [LinearOrder I], Fintype.card I ≤ t →
          ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (e : Face k I) (A : Type w) (B : Type z) [Fintype A] [Fintype B]
                (coarse : LocalVertices V e.val → A) (fine : LocalVertices V e.val → B)
                (parent : B → A),
                (∀ x, coarse x = parent (fine x)) → Fintype.card B ≤ L →
                (∀ α, (labelCell coarse α).Nonempty →
                  ρ * (n : ℝ) ^ k ≤ (labelCell coarse α).card) →
                (∀ β, FaceTest 1 e (labelCell fine β)) →
                (∀ α, (labelCell coarse α).Nonempty → FaceTest s e (labelCell coarse α)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                      (indicator (labelCell f j)) -
                    partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                      (indicator (labelCell f j)) ≤ (ν / ((c : ℝ) + 1)) ^ 2) →
                  ∃ g : LocalVertices V e.val → Fin c,
                    (∀ α, (labelCell coarse α).Nonempty → ∀ j,
                      RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
                        (relativeDensity (labelCell g j) (labelCell coarse α)) γ) ∧
                    ((changedLabels f g).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  let γ₀ : ℝ := min (γ / 2) (1 / 2)
  have hγ₀ : 0 < γ₀ := lt_min (by positivity) (by norm_num)
  have hγ₀1 : γ₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hγbudget : 2 * γ₀ ≤ γ := by
    have h := min_le_left (γ / 2) (1 / 2 : ℝ)
    dsimp only [γ₀]
    linarith
  obtain ⟨δ, hδ, hparams⟩ :=
    exists_cardinal_uniform_weak_face_colour_rebalance.{u, v, w, z}
      c k hc hk hγ₀ hν hρ
  refine ⟨δ, hδ, ?_⟩
  intro L s t
  obtain ⟨_ρfine, _hρfine, horders⟩ := hparams L
  obtain ⟨N, hN, hbuild⟩ := horders s t
  refine ⟨N, hN, ?_⟩
  intro I instI instOrder hI n hn V instV hsize e A B instA instB coarse fine parent
    hrefine hlabels hvolume hfineTest hcoarseTest f hbad hgap
  obtain ⟨g, _hkeep, hregular, hedit⟩ := hbuild I hI n hn V hsize e A B
    coarse fine parent hrefine hlabels hvolume hfineTest f hbad hgap
  exact ⟨g, fun α hα j =>
    ((hregular α hα j).recenter (hcoarseTest α hα) hγ₀.le hγ₀1).mono_error hγbudget,
    hedit⟩

end SingletonTransfer.Regularity
