module

public import SingletonTransfer.Regularity.CardinalUniformSourceRebalance
public import SingletonTransfer.Regularity.ExplicitCoarseRebalance

/-!
# Actual colour rebalancing charged to its individual energy increments

All fine exceptional cells and random rounding are handled by the actual
construction. The remaining edit cost is the sum of chosen square roots
of the individual colour energy increments. This allows a later sum over
all constituents without replacing every increment by their total.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open FacePartition WeightedKernel Reduced.Sampling

universe u v w z

attribute [local instance] Classical.propDecidable

/-- One actual recolouring with numerical cutoffs and its unsummed energy
cost. The source tolerance precedes every fine-label, test and index bound;
the cutoff also pays the total rounding allowance `c * L`. -/
theorem explicit_cardinal_uniform_energy_cost_rebalance
    (c k : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν ρcoarse : ℝ} (hγ : 0 < γ) (hν : 0 < ν) (hρcoarse : 0 < ρcoarse) :
    let δ := coarseRebalanceTolerance c (min (γ/2) (1/2)) ρcoarse
    0 < δ ∧ ∀ L s t : ℕ,
      ∃ N : ℕ, 0 < N ∧
        (∀ n : ℕ, N ≤ n → (c : ℝ) * L ≤ ν * (n : ℝ) ^ k) ∧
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
                (∀ α, (labelCell coarse α).Nonempty → FaceTest s e (labelCell coarse α)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  ∀ ε : Fin c → ℝ, (∀ j, 0 ≤ ε j) →
                    (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                        (indicator (labelCell f j)) -
                      partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                        (indicator (labelCell f j)) ≤ (ε j) ^ 2) →
                    ∃ g : LocalVertices V e.val → Fin c,
                      (∀ α, (labelCell coarse α).Nonempty → ∀ j,
                        RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
                          (relativeDensity (labelCell g j) (labelCell coarse α)) γ) ∧
                      ((changedLabels f g).card : ℝ) ≤
                        (n : ℝ) ^ k / 2 * (∑ j, ε j) + (c : ℝ) * L / 2 := by
  let γ₀ : ℝ := min (γ / 2) (1 / 2)
  have hγ₀ : 0 < γ₀ := lt_min (by positivity) (by norm_num)
  have hγ₀1 : γ₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hγbudget : 2 * γ₀ ≤ γ := by
    have h := min_le_left (γ / 2) (1 / 2 : ℝ)
    dsimp only [γ₀]
    linarith
  let δ := coarseRebalanceTolerance c γ₀ ρcoarse
  let θ := δ
  obtain ⟨hδ,hparams⟩ := explicit_coarse_rebalance_parameters c k hk hγ₀ hν hρcoarse
  have hθ : 0 < θ := hδ
  refine ⟨hδ, ?_⟩
  intro L s t
  obtain ⟨ρfine, hρfine, _hsmall, Nbudget, hNbudget, hbudgets⟩ := hparams L
  obtain ⟨Nsplit, hsplit⟩ := RandomSplit.exists_cardinal_uniform_face_split_budget.{u, v}
    k c s t hk hc hθ hρfine
  let N := max Nbudget Nsplit
  have hN : 0 < N := hNbudget.trans_le (Nat.le_max_left _ _)
  refine ⟨N, hN, ?_, ?_⟩
  · intro n hn
    have hb := (hbudgets n ((Nat.le_max_left _ _).trans hn)).2.1
    linarith
  · intro I instI instOrder hI n hn V instV hsize e A B instA instB coarse fine parent
      hrefine hlabels hvolume hfineTest hcoarseTest f hbad ε hε hgap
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
              γ₀ ^ 2 * (labelCell coarse α).card := by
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
    obtain ⟨g, _hkeep, hregular, hedit⟩ :=
      exists_exceptional_energy_stable_colour_rebalance_regular
        coarse fine parent hrefine good f hc
        (fun _ => FaceTest s e) (fun _ => FaceTest s e)
        (fun _ => faceTestFamily (V := V) s e)
        (by intro β _ S hS _; exact (mem_faceTestFamily s e S).mpr hS)
        (by intro α S hS _ β _ _; exact hS.inter_one hk e (hfineTest β))
        hθ.le hδ.le hγ₀ (fun β hβ => (hgood β hβ).2) hfailure
        ε hε hgap hcoarseBudget
    refine ⟨g, fun α hα j =>
      ((hregular α hα j).recenter (hcoarseTest α hα) hγ₀.le hγ₀1).mono_error hγbudget, ?_⟩
    have hedit' : ((changedLabels f g).card : ℝ) ≤
        (n : ℝ) ^ k / 2 * (∑ j, ε j) + (c / 2 : ℝ) * Fintype.card B := by
      simpa only [hcardX, Nat.cast_pow] using hedit
    calc
      _ ≤ (n : ℝ) ^ k / 2 * (∑ j, ε j) + (c / 2 : ℝ) * Fintype.card B := hedit'
      _ ≤ (n : ℝ) ^ k / 2 * (∑ j, ε j) + (c / 2 : ℝ) * L :=
        add_le_add le_rfl (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hlabels : (Fintype.card B : ℝ) ≤ L)
          (by positivity : (0 : ℝ) ≤ (c : ℝ) / 2))
      _ = _ := by ring

end SingletonTransfer.Regularity
