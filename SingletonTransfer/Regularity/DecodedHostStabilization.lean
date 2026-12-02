module

public import SingletonTransfer.Regularity.HierarchyColourEnergy
public import SingletonTransfer.Regularity.LossyEnergyStabilization
public import SingletonTransfer.Regularity.TwoScaleFaceRegularity

/-!
# Constructed finite stabilization of actual decoded host states

A state contains a changing alphabet, one coherent actual hierarchy, and an
actual source colouring on every constituent. A step first refines the old
hierarchy without changing its source, and then repairs it to a new state
using one compatible face decoder. Both actual decoder errors and actual
source edits are charged. A bounded one-step constructor yields a reachable
stopping triple; no infinite or finite state sequence is supplied.

The constructor and its preserved invariant are explicit premises. These
theorems do not independently construct the regular, equitable, balanced
multirank step required to instantiate that premise.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex

universe u v

attribute [local instance] Classical.propDecidable

/-- The alphabet is part of the state, so successive steps may change it. -/
structure DecodedHostState {I : Type u} [Fintype I] (V : I → Type v) (s k c : ℕ) where
  alphabet : ℕ → ℕ
  hierarchy : Labeling V s alphabet
  source : ∀ e : Face k I, LocalVertices V e.val → Fin c

namespace DecodedHostState

variable {I : Type u} [Fintype I] {V : I → Type v} {s k c : ℕ}

/-- Only the ranks used by the hierarchy enter its bounded size vector. -/
def size (P : DecodedHostState V s k c) (j : Fin s) : ℕ := P.alphabet (j.val + 1)

variable [∀ i, Fintype (V i)]

/-- The state's potential is its actual constituent colour-family energy. -/
def energy (P : DecodedHostState V s k c) : ℝ :=
  hierarchyColourEnergy P.hierarchy P.source

/-- An actual raw refinement followed by a common decoded repair. The
decoder and its errors are witnesses, and source loss uses measured edits. -/
def Step (P R Q : DecodedHostState V s k c) (loss : ℝ) : Prop :=
  R.hierarchy.Refines P.hierarchy ∧ R.source = P.source ∧
    ∃ (decode : ∀ Y : ↥(completeFaces (I := I) s),
        Profile Y.val s Q.alphabet → Fin (R.alphabet Y.val.card))
      (η : ↥(completeFaces (I := I) s) → ℝ),
      (∀ Y, ((changedLabels (R.hierarchy.label Y)
        (fun x => decode Y (ofAssignment (Q.hierarchy.restrict Y.val) x))).card : ℝ) ≤
          η Y * Fintype.card (LocalVertices V Y.val)) ∧
      2 * c * Fintype.card (Face k I) * (∑ Y, η Y) +
        4 * FacePartition.colourEditMass R.source Q.source ≤ loss

variable [∀ i, Nonempty (V i)]

/-- Changing alphabet and source loses only the charged actual edit budget. -/
theorem Step.energy_le {P R Q : DecodedHostState V s k c} {loss : ℝ}
    (h : P.Step R Q loss) : R.energy ≤ Q.energy + loss := by
  obtain ⟨_href, _hsource, decode, η, herror, hbudget⟩ := h
  have he := hierarchyColourEnergy_decoded_source_edit_le R.hierarchy Q.hierarchy
    decode η herror R.source Q.source
  change hierarchyColourEnergy R.hierarchy R.source ≤
    hierarchyColourEnergy Q.hierarchy Q.source + loss
  linarith only [he, hbudget]

/-- The tested raw gain is nonnegative because the intermediate hierarchy
really refines the old one and retains its actual source. -/
theorem Step.raw_gain_nonneg {P R Q : DecodedHostState V s k c} {loss : ℝ}
    (h : P.Step R Q loss) :
    0 ≤ hierarchyColourEnergy R.hierarchy P.source -
      hierarchyColourEnergy P.hierarchy P.source :=
  sub_nonneg.mpr (hierarchyColourEnergy_mono h.1 P.source)

/-- Every admissible state has the same alphabet-independent energy capacity. -/
theorem energy_mem_Icc (P : DecodedHostState V s k c) :
    P.energy ∈ Set.Icc (0 : ℝ) ((c : ℝ) * Fintype.card (Face k I)) :=
  ⟨hierarchyColourEnergy_nonneg P.hierarchy P.source,
    hierarchyColourEnergy_le_card P.hierarchy P.source⟩

end DecodedHostState

variable {I : Type u} [Fintype I] {V : I → Type v}
  [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)] {s k c : ℕ}

/-- A one-step constructor with actual common decoders constructs a finite
reachable stopping triple. Its raw gain is evaluated at the old source.
The same invariant and extra step specification hold at the returned data. -/
theorem exists_bounded_decoded_host_stable_step
    (Inv : DecodedHostState V s k c → Prop)
    (Spec : DecodedHostState V s k c → DecodedHostState V s k c →
      DecodedHostState V s k c → Prop)
    (step : ℕ → ℕ) (U : ℕ) (loss : ℝ)
    (hstep : ∀ P, Inv P → ∀ t, t ≤ U → (∀ j, P.size j ≤ t) →
      ∃ R Q, Inv Q ∧ Spec P R Q ∧ P.Step R Q loss ∧
        (∀ j, R.size j ≤ step t) ∧ ∀ j, Q.size j ≤ step t)
    (P₀ : DecodedHostState V s k c) (hP₀ : Inv P₀) {t : ℕ}
    (ht : ∀ j, P₀.size j ≤ t) (ε : ℝ) (L : ℕ)
    (hbound : stabilizationBound step t L ≤ U)
    (hL : (c : ℝ) * Fintype.card (Face k I) < (ε - loss) * (L : ℝ)) :
    ∃ P R Q : DecodedHostState V s k c,
      Relation.ReflTransGen
        (fun A B => ∃ C, Inv B ∧ Spec A C B ∧ A.Step C B loss) P₀ P ∧
      Inv P ∧ Inv Q ∧ Spec P R Q ∧ P.Step R Q loss ∧
      (∀ j, P.size j ≤ stabilizationBound step t L) ∧
      (∀ j, R.size j ≤ stabilizationBound step t L) ∧
      (∀ j, Q.size j ≤ stabilizationBound step t L) ∧
      hierarchyColourEnergy R.hierarchy P.source -
        hierarchyColourEnergy P.hierarchy P.source ≤ ε := by
  let Next (P R Q : DecodedHostState V s k c) := Spec P R Q ∧ P.Step R Q loss
  have hnext : ∀ P, Inv P → ∀ z, z ≤ U → (∀ j, P.size j ≤ z) →
      ∃ R Q, Inv Q ∧ Next P R Q ∧
        (∀ j, R.size j ≤ step z) ∧ ∀ j, Q.size j ≤ step z := by
    intro P hP z hz hsize
    obtain ⟨R, Q, hQ, hspec, hactual, hRsize, hQsize⟩ := hstep P hP z hz hsize
    exact ⟨R, Q, hQ, ⟨hspec, hactual⟩, hRsize, hQsize⟩
  obtain ⟨P, R, Q, hreach, hP, hQ, hnext', hsizeP, hsizeR, hsizeQ, hgap⟩ :=
    exists_bounded_lossy_stable_step DecodedHostState.size DecodedHostState.energy
      Inv Next (fun P _ => P.energy_mem_Icc) step U hnext loss
      (fun _ _ _ _ _ h => h.2.energy_le) P₀ hP₀ ht ε L hbound hL
  refine ⟨P, R, Q, hreach, hP, hQ, hnext'.1, hnext'.2, hsizeP, hsizeR, hsizeQ, ?_⟩
  change hierarchyColourEnergy R.hierarchy R.source -
    hierarchyColourEnergy P.hierarchy P.source ≤ ε at hgap
  rwa [hnext'.2.2.1] at hgap

/-- The stopping bound is chosen before the actual vertex classes, hierarchy,
source colours, invariant, and step specification. The supplied constructor
is needed only on its displayed finite input-size range. -/
theorem exists_uniform_decoded_host_stabilization_bound
    (s k c t : ℕ) (I : Type u) [Fintype I]
    (step : ℕ → ℕ) (ε loss : ℝ) (hε : loss < ε) :
    ∃ T : ℕ, 0 < T ∧
      ∀ (V : I → Type v) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (Inv : DecodedHostState V s k c → Prop)
        (Spec : DecodedHostState V s k c → DecodedHostState V s k c →
          DecodedHostState V s k c → Prop),
        (∀ P, Inv P → ∀ z, z ≤ T → (∀ j, P.size j ≤ z) →
          ∃ R Q, Inv Q ∧ Spec P R Q ∧ P.Step R Q loss ∧
            (∀ j, R.size j ≤ step z) ∧ ∀ j, Q.size j ≤ step z) →
        ∀ P₀ : DecodedHostState V s k c, Inv P₀ → (∀ j, P₀.size j ≤ t) →
          ∃ P R Q : DecodedHostState V s k c,
            Relation.ReflTransGen
              (fun A B => ∃ C, Inv B ∧ Spec A C B ∧ A.Step C B loss) P₀ P ∧
            Inv P ∧ Inv Q ∧ Spec P R Q ∧ P.Step R Q loss ∧
            (∀ j, P.size j ≤ T) ∧ (∀ j, R.size j ≤ T) ∧ (∀ j, Q.size j ≤ T) ∧
            hierarchyColourEnergy R.hierarchy P.source -
              hierarchyColourEnergy P.hierarchy P.source ≤ ε := by
  let M : ℝ := (c : ℝ) * Fintype.card (Face k I)
  let L := energyStepCount M (ε - loss)
  let B := stabilizationBound step t L
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _), ?_⟩
  intro W instFiniteW instNonemptyW Inv Spec hstep P₀ hP₀ ht
  obtain ⟨P, R, Q, hreach, hP, hQ, hspec, hactual, hsizeP, hsizeR, hsizeQ, hgap⟩ :=
    exists_bounded_decoded_host_stable_step Inv Spec step (max 1 B) loss hstep P₀ hP₀ ht
      ε L (le_max_right _ _) (energyStepCount_spec M (sub_pos.mpr hε))
  exact ⟨P, R, Q, hreach, hP, hQ, hspec, hactual,
    fun j => (hsizeP j).trans (le_max_right _ _),
    fun j => (hsizeR j).trans (le_max_right _ _),
    fun j => (hsizeQ j).trans (le_max_right _ _), hgap⟩

end SingletonTransfer.Regularity.ComplexPartition
