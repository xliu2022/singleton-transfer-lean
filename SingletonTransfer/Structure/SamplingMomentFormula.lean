module

public import SingletonTransfer.Structure.SamplingMomentGraph
public import SingletonTransfer.Structure.SamplingExtensions

/-!
# The genuine kernel mixed-moment identity

The enlarged graph's homomorphism integral is evaluated by the actual
product-law gluing.  Fubini then integrates each independent fresh block.
The shared old pair coordinate remains fixed throughout, so the factors are
the paper's conditional densities `c_W(x,y,u)`.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon.MomentAttachment

open MeasureTheory Sampling Function
open scoped BigOperators unitInterval

universe u v w
variable {n : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]
variable {Ω : Type w} [MeasurableSpace Ω]

def completionIntegrand (W : Hypergraphon (n + 3) Ω) (endpoints : T → Pair V) (i : T)
    (x : Coordinates (n + 3) V Ω × PairCompletion (n + 1) Ω) : ℝ :=
  W.value (pairCoordinates (x.1.1 (endpoints i).val.1) (x.1.1 (endpoints i).val.2)
    (overwritePairCoordinate (x.1.2 (pairFace endpoints i)) x.2))

omit [Fintype V] [Fintype T] [DecidableEq T] in
theorem measurable_completionIntegrand (W : Hypergraphon (n + 3) Ω)
    (endpoints : T → Pair V) (i : T) :
    Measurable (completionIntegrand W endpoints i) := by
  unfold completionIntegrand
  apply W.measurable_value.comp
  unfold pairCoordinates overwritePairCoordinate
  fun_prop

def extensionProduct (W : Hypergraphon (n + 3) Ω) (A : KGraph (n + 3) V)
    (endpoints : T → Pair V) : CoreSpace n V T Ω → ℝ :=
  extensionIntegrand (W.homIntegrand A) (completionIntegrand W endpoints)

/-- Exact conditional product formula for the explicitly constructed simple graph. -/
theorem homDensity_graph (W : Hypergraphon (n + 3) Ω) (A : KGraph (n + 3) V)
    (endpoints : T → Pair V) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homDensity μ (graph A endpoints) =
      ∫ x : Coordinates (n + 3) V Ω, W.homIntegrand A x * ∏ i : T,
        W.conditionalPairDensity μ (x.1 (endpoints i).val.1) (x.1 (endpoints i).val.2)
          (x.2 (pairFace endpoints i)) ∂coordinateMeasure μ := by
  have hconst : vertexLaw (n := n) (T := T) μ (fun _ : V => μ) =
      (fun _ : Vertex n V T => μ) := by
    funext i
    cases i <;> rfl
  have hm := measurePreserving_glue (n := n) endpoints μ (fun _ : V => μ)
  rw [hconst, coordinateMeasureWith_const] at hm
  calc
    _ = ∫ x : GlueSpace n V T Ω,
        W.homIntegrand (graph A endpoints) (glue endpoints x)
          ∂glueMeasure μ (fun _ : V => μ) := by
      unfold homDensity
      rw [← hm.map_eq]
      exact integral_map_of_stronglyMeasurable hm.measurable
        (W.measurable_homIntegrand (graph A endpoints)).stronglyMeasurable
    _ = ∫ x : GlueSpace n V T Ω, extensionProduct W A endpoints x.1
        ∂glueMeasure μ (fun _ : V => μ) := by
      apply integral_congr_ae
      apply ae_of_all
      intro x
      exact homIntegrand_graph_glue W A endpoints x
    _ = ∫ x : CoreSpace n V T Ω, extensionProduct W A endpoints x
        ∂coreMeasure μ (fun _ : V => μ) := by
      simp only [glueMeasure, integral_fun_fst, probReal_univ, one_smul]
    _ = _ := by
      exact integral_extensionIntegrand
        (W.measurable_homIntegrand A) (measurable_completionIntegrand W endpoints)
        (fun x => ⟨W.homIntegrand_nonneg A x, W.homIntegrand_le_one A x⟩)
        (fun _ _ => ⟨W.nonneg _, W.le_one _⟩)

end SingletonTransfer.Structure.Hypergraphon.MomentAttachment
