module

public import SingletonTransfer.Structure.SamplingMomentAttachments
public import SingletonTransfer.Structure.SamplingChangedLaws

/-!
# Product-law gluing for arbitrary repeated pair attachments

Every occurrence has an independent fresh completion block.  Occurrences at
the same original pair use the same original pair coordinate.  Unused proper
faces are filled independently, giving the actual enlarged sampling law.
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

attribute [local instance] Classical.propDecidable

abbrev CoreSpace (n : ℕ) (V : Type u) (T : Type v) (Ω : Type w) :=
  Coordinates (n + 3) V Ω × (T → PairCompletion (n + 1) Ω)

abbrev GlueSpace (n : ℕ) (V : Type u) (T : Type v) (Ω : Type w) :=
  CoreSpace n V T Ω × (AuxFace (n + 3) (Vertex n V T) → I)

def coreMeasure (μ : Measure Ω) (ν : V → Measure Ω) : Measure (CoreSpace n V T Ω) :=
  (coordinateMeasureWith ν).prod (Measure.pi fun _ : T => pairCompletionMeasure μ)

def glueMeasure (μ : Measure Ω) (ν : V → Measure Ω) : Measure (GlueSpace n V T Ω) :=
  (coreMeasure μ ν).prod
    (Measure.pi fun _ : AuxFace (n + 3) (Vertex n V T) => (volume : Measure I))

instance coreMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (coreMeasure (n := n) (T := T) μ ν) := by
  unfold coreMeasure
  infer_instance

instance glueMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (glueMeasure (n := n) (T := T) μ ν) := by
  unfold glueMeasure
  infer_instance

def vertexLaw (μ : Measure Ω) (ν : V → Measure Ω) : Vertex n V T → Measure Ω :=
  Sum.elim ν (fun _ => μ)

instance vertexLaw_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (j : Vertex n V T) :
    IsProbabilityMeasure (vertexLaw μ ν j) := by
  cases j <;> dsimp [vertexLaw] <;> infer_instance

def blockCoordinates (x : CoreSpace n V T Ω) :
    (Vertex n V T → Ω) × (BlockFace n V T → I) :=
  (Sum.elim x.1.1 (fun a => (x.2 a.1).1 a.2),
    Sum.elim x.1.2 (fun a => (x.2 a.1).2 a.2))

def glue (endpoints : T → Pair V) (x : GlueSpace n V T Ω) :
    Coordinates (n + 3) (Vertex n V T) Ω :=
  ((blockCoordinates x.1).1,
    fun s => Sum.elim (blockCoordinates x.1).2 x.2 (faceSelector endpoints s))

omit [DecidableEq T] in
theorem measurePreserving_blockCoordinates (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (blockCoordinates (n := n) (V := V) (T := T) (Ω := Ω))
      (coreMeasure μ ν)
      ((Measure.pi (vertexLaw μ ν)).prod
        (Measure.pi fun _ : BlockFace n V T => (volume : Measure I))) := by
  let μL := Measure.pi (fun _ : Fin (n + 1) => μ)
  let auxC := Measure.pi (fun _ : AuxFace (n + 3) (Fin (n + 3)) => (volume : Measure I))
  let auxB := Measure.pi (fun _ : AuxFace (n + 3) V => (volume : Measure I))
  have hspread := measurePreserving_arrowProdEquivProdArrow
    (Fin (n + 1) → Ω) (AuxFace (n + 3) (Fin (n + 3)) → I) T
    (fun _ => μL) (fun _ => auxC)
  have hshuffle := (measurePreserving_shuffle (Measure.pi ν) auxB
    (Measure.pi fun _ : T => μL) (Measure.pi fun _ : T => auxC)).comp
      ((MeasurePreserving.id ((Measure.pi ν).prod auxB)).prod hspread)
  have hvertex := (measurePreserving_sumPiEquivProdPi_symm
    (vertexLaw (n := n) (T := T) μ ν)).comp
    ((MeasurePreserving.id (Measure.pi ν)).prod
      (measurePreserving_uncurry (fun (_ : T) (_ : Fin (n + 1)) => μ)))
  have haux := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : BlockFace n V T => (volume : Measure I))).comp
      ((MeasurePreserving.id auxB).prod
        (measurePreserving_uncurry (fun (_ : T) (_ : AuxFace (n + 3) (Fin (n + 3))) =>
          (volume : Measure I))))
  convert (hvertex.prod haux).comp hshuffle using 1 <;> rfl

/-- The full host coordinates have exactly the intended product distribution. -/
theorem measurePreserving_glue (endpoints : T → Pair V)
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (glue (n := n) (Ω := Ω) endpoints) (glueMeasure μ ν)
      (coordinateMeasureWith (vertexLaw μ ν)) := by
  let auxS := Measure.pi (fun _ : BlockFace n V T => (volume : Measure I))
  let auxT := Measure.pi (fun _ : AuxFace (n + 3) (Vertex n V T) => (volume : Measure I))
  have hflat := (measurePreserving_prodAssoc
    (Measure.pi (vertexLaw (n := n) (T := T) μ ν)) auxS auxT).comp
    ((measurePreserving_blockCoordinates μ ν).prod (MeasurePreserving.id auxT))
  have haux := (measurePreserving_coordinateRestriction
    (fun _ : BlockFace n V T ⊕ AuxFace (n + 3) (Vertex n V T) => (volume : Measure I))
    (faceSelector endpoints)).comp (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : BlockFace n V T ⊕ AuxFace (n + 3) (Vertex n V T) => (volume : Measure I)))
  convert ((MeasurePreserving.id
    (Measure.pi (vertexLaw (n := n) (T := T) μ ν))).prod haux).comp hflat using 1 <;> rfl

omit [Fintype V] [Fintype T] [DecidableEq T] [MeasurableSpace Ω] in
theorem restrict_glue_old (endpoints : T → Pair V) (x : GlueSpace n V T Ω) :
    restrict oldEmbedding (glue endpoints x) = x.1.1 := by
  apply Prod.ext
  · rfl
  · funext s
    change Sum.elim (blockCoordinates x.1).2 x.2
      (faceSelector endpoints (mapAuxFace oldEmbedding s)) = _
    rw [faceSelector_old]
    rfl

omit [Fintype V] [Fintype T] [DecidableEq T] [MeasurableSpace Ω] in
/-- The old pair coordinate is shared even when several blocks have the same endpoints. -/
theorem restrict_glue_edge (endpoints : T → Pair V) (x : GlueSpace n V T Ω) (i : T) :
    restrict (edgeEmbedding endpoints i) (glue endpoints x) =
      pairCoordinates (x.1.1.1 (endpoints i).val.1) (x.1.1.1 (endpoints i).val.2)
        (overwritePairCoordinate (x.1.1.2 (pairFace endpoints i)) (x.1.2 i)) := by
  apply Prod.ext
  · funext j
    refine Fin.cases ?_ (fun k => Fin.cases ?_ (fun l => ?_) k) j <;> rfl
  · funext s
    change Sum.elim (blockCoordinates x.1).2 x.2
      (faceSelector endpoints (mapAuxFace (edgeEmbedding endpoints i) s)) =
        Function.update (x.1.2 i).2 (firstPairFace n) (x.1.1.2 (pairFace endpoints i)) s
    by_cases hs : s = firstPairFace n
    · subst s
      rw [faceSelector_pair, Function.update_self]
      rfl
    · rw [faceSelector_private endpoints i ⟨s, hs⟩, Function.update_of_ne hs]
      rfl

end SingletonTransfer.Structure.Hypergraphon.MomentAttachment
