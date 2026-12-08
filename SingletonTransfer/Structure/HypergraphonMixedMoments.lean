module

public import SingletonTransfer.Structure.SamplingMomentFormula
public import SingletonTransfer.Structure.SamplingKernelRelabel
public import SingletonTransfer.Structure.FiniteMixedPowers

/-!
# Mixed moments converge to the actual conditional-pair moments

The finite and measurable calculations use the very same simple test graph.
Its ordinary homomorphism limit is the original edge integrand multiplied by
the powers of `c_W(x,y,u)`.  Each repeated pair retains its one shared old
coordinate.  No replacement of a higher-order hypergraphon by a vertex-only
kernel is made here.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Filter
open scoped BigOperators Topology unitInterval

universe u v w
variable {n : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
variable {Ω : Type w} [MeasurableSpace Ω]

/-- The actual conditional mixed moment on the full old-coordinate law. -/
def conditionalMixedMoment (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    (A : KGraph (n + 3) V) (edgePowers : Finset V → ℕ)
    (endpoints : T → MomentAttachment.Pair V) (pairPowers : T → ℕ) : ℝ :=
  ∫ x : Coordinates (n + 3) V Ω,
    W.homIntegrand (positivePowerPattern A edgePowers) x * ∏ i : T,
      W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
        (x.2 (MomentAttachment.pairFace endpoints i)) ^ pairPowers i ∂coordinateMeasure μ

/-- The finite mixed-moment test is evaluated in a genuine hypergraphon by
the corresponding conditional mixed moment, with all shared coordinates retained. -/
theorem homDensity_mixedMomentTest (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (n + 3) V) (edgePowers : Finset V → ℕ)
    (endpoints : T → MomentAttachment.Pair V) (pairPowers : T → ℕ) :
    W.homDensity μ (mixedMomentTest A edgePowers
      (fun i => (endpoints i).val.1) (fun i => (endpoints i).val.2) pairPowers
      (fun i => (endpoints i).property)).2 =
      W.conditionalMixedMoment μ A edgePowers endpoints pairPowers := by
  unfold mixedMomentTest pairMomentTest
  rw [W.homDensity_relabel]
  let repeated : (Σ i : T, Fin (pairPowers i)) → MomentAttachment.Pair V :=
    fun i => endpoints i.1
  change W.homDensity μ
    (MomentAttachment.graph (positivePowerPattern A edgePowers) repeated) = _
  rw [MomentAttachment.homDensity_graph]
  unfold conditionalMixedMoment
  apply integral_congr_ae
  apply ae_of_all
  intro x
  dsimp only
  congr 1
  rw [Fintype.prod_sigma]
  simp only [repeated, MomentAttachment.pairFace, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- The complete mixed-moment assertion in the proof of Lemma 4.1, before
the subsequent compact moment-determinacy and thresholding arguments. -/
theorem tendsto_finiteMixedMoment (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (A : KGraph (n + 3) V) (edgePowers : Finset V → ℕ)
    (endpoints : T → MomentAttachment.Pair V) (pairPowers : T → ℕ)
    (N : ℕ → ℕ) (G : (j : ℕ) → KGraph (n + 3) (Fin (N j)))
    (hN : Tendsto N atTop atTop)
    (hG : ∀ B : FiniteGraph (n + 3),
      Tendsto (fun j => finiteHomDensity B (G j)) atTop (nhds (W.homDensity μ B.2))) :
    Tendsto (fun j => finiteMixedMoment A edgePowers
      (fun i => (endpoints i).val.1) (fun i => (endpoints i).val.2) pairPowers (G j))
      atTop (nhds (W.conditionalMixedMoment μ A edgePowers endpoints pairPowers)) := by
  have h := tendsto_finiteMixedMoment_of_homDensities A edgePowers
    (fun i => (endpoints i).val.1) (fun i => (endpoints i).val.2) pairPowers
    (fun i => (endpoints i).property) N G hN (fun B => W.homDensity μ B.2) hG
  rwa [W.homDensity_mixedMomentTest μ A edgePowers endpoints pairPowers] at h

end SingletonTransfer.Structure.Hypergraphon
