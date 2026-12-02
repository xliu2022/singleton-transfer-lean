module

public import SingletonTransfer.Regularity.FixedEnergyFaceRebalance
public import SingletonTransfer.Regularity.SmallCoarseRepair

/-!
# Face-colour rebalancing without a coarse-volume lower bound

A bound on the coarse alphabet controls the total mass of small coarse
cells. Rebalance on the large coarse cells using half the edit budget,
then make every small coarse cell monochromatic using the other half.
The resulting colouring is regular at its own actual density on every
nonempty coarse cell.

The source regularity tolerance is chosen before the fine-label bound
and the face-test count. The explicit energy tolerance depends only on
the desired edit budget and the number of colours.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open FacePartition WeightedKernel Reduced.Sampling

universe u v w z

attribute [local instance] Classical.propDecidable

/-- A bounded coarse alphabet suffices for actual-density regularity on
every nonempty coarse cell. There is no lower volume hypothesis on those
cells. The source tolerance precedes both the fine-label bound and the
face-test count, while the energy increment has the fixed explicit bound
`(ν / (2 * (c + 1))) ^ 2`. -/
theorem exists_volume_free_face_colour_rebalance
    (c k H : ℕ) (hc : 0 < c) (hk : 1 ≤ k)
    {γ ν : ℝ} (hγ : 0 < γ) (hν : 0 < ν) :
    ∃ δ : ℝ, 0 < δ ∧
      ∀ L : ℕ,
        ∀ (s : ℕ) (I : Type u) [Fintype I] [LinearOrder I],
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (e : Face k I) (A : Type w) (B : Type z) [Fintype A] [Fintype B]
                (coarse : LocalVertices V e.val → A) (fine : LocalVertices V e.val → B)
                (parent : B → A),
                (∀ x, coarse x = parent (fine x)) →
                Fintype.card A ≤ H → Fintype.card B ≤ L →
                (∀ β, FaceTest 1 e (labelCell fine β)) →
                (∀ α, (labelCell coarse α).Nonempty → FaceTest s e (labelCell coarse α)) →
                ∀ f : LocalVertices V e.val → Fin c,
                  (∀ j, ((irregularCellAssignments fine f (fun _ => FaceTest s e) δ j).card : ℝ) ≤
                    δ * (n : ℝ) ^ k) →
                  (∀ j, partitionEnergy (uniformWeight (LocalVertices V e.val)) fine
                      (indicator (labelCell f j)) -
                    partitionEnergy (uniformWeight (LocalVertices V e.val)) coarse
                      (indicator (labelCell f j)) ≤ (ν / (2 * ((c : ℝ) + 1))) ^ 2) →
                  ∃ h : LocalVertices V e.val → Fin c,
                    (∀ α, (labelCell coarse α).Nonempty → ∀ j,
                      RegularOn (labelCell h j) (labelCell coarse α) (FaceTest s e)
                        (relativeDensity (labelCell h j) (labelCell coarse α)) γ) ∧
                    ((changedLabels f h).card : ℝ) ≤ ν * (n : ℝ) ^ k := by
  let γ₀ : ℝ := min (γ / 2) (1 / 2)
  let μ : ℝ := ν / 2
  let ρ : ℝ := ν / (2 * ((H : ℝ) + 1))
  have hγ₀ : 0 < γ₀ := lt_min (by positivity) (by norm_num)
  have hγ₀1 : γ₀ ≤ 1 := (min_le_right _ _).trans (by norm_num)
  have hγbudget : 2 * γ₀ ≤ γ := by
    have h := min_le_left (γ / 2) (1 / 2 : ℝ)
    dsimp only [γ₀]
    linarith
  have hμ : 0 < μ := by dsimp only [μ]; positivity
  have hρ : 0 < ρ := by dsimp only [ρ]; positivity
  have hρid : ρ * (2 * ((H : ℝ) + 1)) = ν := div_mul_cancel₀ _ (by positivity)
  have hρbudget : (H : ℝ) * ρ ≤ ν / 2 := by
    nlinarith only [hρid, hρ]
  have henergy : μ / ((c : ℝ) + 1) = ν / (2 * ((c : ℝ) + 1)) := by
    dsimp only [μ]
    rw [div_div]
  obtain ⟨δ, hδ, hparams⟩ :=
    exists_weak_face_colour_rebalance_fixed_energy_on_coarse_cells.{u, v, w, z}
      c k hc hk hγ₀ hμ hρ
  refine ⟨δ, hδ, ?_⟩
  intro L
  obtain ⟨ρfine, _hρfine, horders⟩ := hparams L
  intro s I instI instOrder
  obtain ⟨N, hN, hfinal⟩ := horders s I
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize e A B instA instB coarse fine parent hrefine
    hcoarseLabels hfineLabels hfineTest hcoarseTest f hbad hgap
  let selected : A → Prop := fun α => ρ * (n : ℝ) ^ k ≤ (labelCell coarse α).card
  obtain ⟨g, _hkeep, hregular, hedit⟩ :=
    hfinal n hn V hsize e A B coarse fine parent selected hrefine hfineLabels
      (fun _ hselected _ => hselected) hfineTest f hbad (by simpa only [henergy] using hgap)
  have hlarge (α : A) (hα : ρ * (n : ℝ) ^ k ≤ (labelCell coarse α).card)
      (hnonempty : (labelCell coarse α).Nonempty) (j : Fin c) :
      RegularOn (labelCell g j) (labelCell coarse α) (FaceTest s e)
        (relativeDensity (labelCell g j) (labelCell coarse α)) γ :=
    ((hregular α hα hnonempty j).recenter
      (hcoarseTest α hnonempty) hγ₀.le hγ₀1).mono_error hγbudget
  let c₀ : Fin c := ⟨0, hc⟩
  let h := collapseSmallLabelCells coarse g c₀ (ρ * (n : ℝ) ^ k)
  refine ⟨h, ?_, ?_⟩
  · intro α _hα j
    have hdec : (fun (x y : LocalVertices V e.val) => Fintype.decidablePiFintype x y) =
        (fun x y => Classical.propDecidable (x = y)) := Subsingleton.elim _ _
    have hlarge' := hlarge
    rw [hdec] at hlarge' ⊢
    exact regularOn_collapseSmallLabelCells coarse g c₀ (ρ * (n : ℝ) ^ k)
      (fun _ => FaceTest s e) hγ hlarge' α j
  · have hτ : 0 ≤ ρ * (n : ℝ) ^ k :=
      mul_nonneg hρ.le (pow_nonneg (Nat.cast_nonneg _) _)
    have hcollapse := card_changedLabels_collapseSmallLabelCells_from_le coarse f g c₀ hτ
    calc
      _ ≤ (changedLabels f g).card + Fintype.card A * (ρ * (n : ℝ) ^ k) := hcollapse
      _ ≤ μ * (n : ℝ) ^ k + (H : ℝ) * (ρ * (n : ℝ) ^ k) :=
        add_le_add hedit (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcoarseLabels) hτ)
      _ = μ * (n : ℝ) ^ k + ((H : ℝ) * ρ) * (n : ℝ) ^ k := by ring
      _ ≤ μ * (n : ℝ) ^ k + (ν / 2) * (n : ℝ) ^ k :=
        add_le_add le_rfl
          (mul_le_mul_of_nonneg_right hρbudget (pow_nonneg (Nat.cast_nonneg _) _))
      _ = ν * (n : ℝ) ^ k := by dsimp only [μ]; ring

end SingletonTransfer.Regularity
