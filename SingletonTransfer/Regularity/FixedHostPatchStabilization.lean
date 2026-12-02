module

public import SingletonTransfer.Regularity.InjectedPartitionEnergy
public import SingletonTransfer.Regularity.LossyEnergyStabilization
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Bounded stabilization on one fixed original host

Changing child domains is represented by actual injected patches on the
same finite host. The numerical partition alphabet may change; the host
measure and source colour set stay fixed. Actual decoder and source edits
prove every energy loss, rather than supplying an energy comparison as an
assumption. Geometric regularity and its one-step constructor remain an
explicit invariant and specification in the final stopping theorem.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open scoped BigOperators
open WeightedKernel

universe u v

attribute [local instance] Classical.propDecidable

/-- A numerical partition and actual source on the fixed original domain. -/
structure FixedHostState (X : Type u) (c : ℕ) where
  alphabet : ℕ
  partition : X → Fin alphabet
  source : X → Fin c

namespace FixedHostState

variable {X : Type u} {Y : Type v} {c : ℕ}

/-- An actual child system is inserted while retaining the old outside data.
The sum alphabet is encoded bijectively, so its size is exactly a+b. -/
def patch (P : FixedHostState X c) (ι : Y ↪ X) (b : ℕ)
    (q : Y → Fin b) (g : Y → Fin c) : FixedHostState X c where
  alphabet := P.alphabet + b
  partition := finSumFinEquiv ∘ patchPartition ι P.partition q
  source := Function.extend ι g P.source

variable [Fintype X] [DecidableEq X]

def energy (μ : X → ℝ) (P : FixedHostState X c) : ℝ :=
  partitionColourEnergy μ P.partition P.source

/-- A raw refinement at the old source followed by actual decoded repair. -/
def Step (μ : X → ℝ) (P R Q : FixedHostState X c) (loss : ℝ) : Prop :=
  P.partition.FactorsThrough R.partition ∧ R.source = P.source ∧
    ∃ decode : Fin Q.alphabet → Fin R.alphabet,
      2 * c * mass μ (changedLabels R.partition (decode ∘ Q.partition)) +
        4 * mass μ (changedLabels R.source Q.source) ≤ loss

/-- Every admissible step's energy loss follows from actual edit masses. -/
theorem Step.energy_le {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {P R Q : FixedHostState X c} {loss : ℝ} (h : Step μ P R Q loss) :
    R.energy μ ≤ Q.energy μ + loss := by
  obtain ⟨_href, _hsource, decode, hbudget⟩ := h
  have he := partitionColourEnergy_le_of_decoder_source_edit hμ R.partition Q.partition
    decode R.source Q.source
  simp only [Fintype.card_fin] at he
  change partitionColourEnergy μ R.partition R.source ≤
    partitionColourEnergy μ Q.partition Q.source + loss
  linarith only [he, hbudget]

omit [DecidableEq X] in
/-- The raw gain is evaluated at precisely the same original-domain source. -/
theorem Step.raw_gain_nonneg {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    {P R Q : FixedHostState X c} {loss : ℝ} (h : Step μ P R Q loss) :
    0 ≤ R.energy μ - P.energy μ := by
  apply sub_nonneg.mpr
  unfold energy partitionColourEnergy
  rw [h.2.1]
  exact Finset.sum_le_sum (fun j _ =>
    partitionEnergy_mono hμ P.partition R.partition _ h.1)

/-- A fixed subprobability measure gives capacity c at every later domain. -/
theorem energy_mem_Icc {μ : X → ℝ} (hμ : ∀ x, 0 ≤ μ x)
    (hmass : mass μ Finset.univ ≤ 1) (P : FixedHostState X c) :
    P.energy μ ∈ Set.Icc (0 : ℝ) c := by
  refine ⟨partitionColourEnergy_nonneg hμ _ _, ?_⟩
  have hcap := partitionColourEnergy_le_card_mul_mass hμ P.partition P.source
  have hs := mul_le_mul_of_nonneg_left hmass (Nat.cast_nonneg c)
  simp only [Fintype.card_fin] at hcap
  change partitionColourEnergy μ P.partition P.source ≤ c
  linarith only [hcap, hs]

variable [Fintype Y]

/-- The concrete injected patch supplies a valid step, with the actual
child errors charged once in the common host and no outside error term. -/
theorem step_patch {μ : X → ℝ} (P R : FixedHostState X c)
    (href : P.partition.FactorsThrough R.partition) (hsource : R.source = P.source)
    (ι : Y ↪ X) (b : ℕ) (q : Y → Fin b) (g : Y → Fin c)
    (decode : Fin b → Fin R.alphabet) {loss : ℝ}
    (hbudget : 2 * c * mass μ
      ((changedLabels (R.partition ∘ ι) (decode ∘ q)).image ι) +
        4 * mass μ ((changedLabels (R.source ∘ ι) g).image ι) ≤ loss) :
    Step μ P R (R.patch ι b q g) loss := by
  let D : Fin (R.alphabet + b) → Fin R.alphabet :=
    Sum.elim id decode ∘ finSumFinEquiv.symm
  refine ⟨href, hsource, D, ?_⟩
  change 2 * c * mass μ (changedLabels R.partition
    (D ∘ (finSumFinEquiv ∘ patchPartition ι R.partition q))) +
      4 * mass μ (changedLabels R.source (Function.extend ι g R.source)) ≤ loss
  have hD : D ∘ (finSumFinEquiv ∘ patchPartition ι R.partition q) =
      Sum.elim id decode ∘ patchPartition ι R.partition q := by
    funext x
    simp only [D, Function.comp_apply, Equiv.symm_apply_apply]
  rw [hD, changedLabels_decode_patchPartition]
  change 2 * c * mass μ ((changedLabels (R.partition ∘ ι) (decode ∘ q)).image ι) +
    4 * mass μ (changedLabels R.source (Function.extend ι g R.source)) ≤ loss
  rw [changedLabels_extend_eq_image ι ι.injective]
  exact hbudget

end FixedHostState

variable {X : Type u} [Fintype X] [DecidableEq X] {c : ℕ}

/-- A bounded actual repair constructor forces a reachable stopping step.
All changing child systems are evaluated in one fixed host measure, whose
capacity is independent of their number of classes and partition labels. -/
theorem exists_bounded_fixed_host_stable_step
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hmass : mass μ Finset.univ ≤ 1)
    (Inv : FixedHostState X c → Prop)
    (Spec : FixedHostState X c → FixedHostState X c → FixedHostState X c → Prop)
    (step : ℕ → ℕ) (U : ℕ) (loss : ℝ)
    (hstep : ∀ P, Inv P → ∀ t, t ≤ U → P.alphabet ≤ t →
      ∃ R Q, Inv Q ∧ Spec P R Q ∧ FixedHostState.Step μ P R Q loss ∧
        R.alphabet ≤ step t ∧ Q.alphabet ≤ step t)
    (P₀ : FixedHostState X c) (hP₀ : Inv P₀) {t : ℕ} (ht : P₀.alphabet ≤ t)
    (ε : ℝ) (L : ℕ) (hbound : stabilizationBound step t L ≤ U)
    (hL : (c : ℝ) < (ε - loss) * (L : ℝ)) :
    ∃ P R Q : FixedHostState X c,
      Relation.ReflTransGen
        (fun A B => ∃ C, Inv B ∧ Spec A C B ∧ FixedHostState.Step μ A C B loss) P₀ P ∧
      Inv P ∧ Inv Q ∧ Spec P R Q ∧ FixedHostState.Step μ P R Q loss ∧
      P.alphabet ≤ stabilizationBound step t L ∧
      R.alphabet ≤ stabilizationBound step t L ∧
      Q.alphabet ≤ stabilizationBound step t L ∧
      R.energy μ - P.energy μ ≤ ε := by
  let size (P : FixedHostState X c) (_ : Unit) : ℕ := P.alphabet
  let Next (P R Q : FixedHostState X c) := Spec P R Q ∧ FixedHostState.Step μ P R Q loss
  have hn : ∀ P, Inv P → ∀ z, z ≤ U → (∀ j, size P j ≤ z) →
      ∃ R Q, Inv Q ∧ Next P R Q ∧
        (∀ j, size R j ≤ step z) ∧ ∀ j, size Q j ≤ step z := by
    intro P hP z hz hsize
    obtain ⟨R, Q, hQ, hspec, hactual, hRsize, hQsize⟩ := hstep P hP z hz (hsize ())
    exact ⟨R, Q, hQ, ⟨hspec, hactual⟩, fun _ => hRsize, fun _ => hQsize⟩
  obtain ⟨P, R, Q, hreach, hP, hQ, hn', hsizeP, hsizeR, hsizeQ, hgap⟩ :=
    exists_bounded_lossy_stable_step size (FixedHostState.energy μ) Inv Next
      (fun P _ => P.energy_mem_Icc hμ hmass) step U hn loss
      (fun _ _ _ _ _ h => h.2.energy_le hμ) P₀ hP₀ (fun _ => ht) ε L hbound hL
  exact ⟨P, R, Q, hreach, hP, hQ, hn'.1, hn'.2,
    hsizeP (), hsizeR (), hsizeQ (), hgap⟩

end SingletonTransfer.Regularity
