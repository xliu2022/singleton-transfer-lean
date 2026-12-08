module

public import SingletonTransfer.Structure.SamplingPairAttachments
public import SingletonTransfer.Structure.SamplingChangedLaws

/-!
# A genuine product-law gluing for simultaneous pair completions

The input consists of the old shared coordinates, one independent completion
block per ordered pair, and independent unused-face coordinates. Selecting
distinct coordinates gives precisely the ordinary enlarged sample law.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon.PairAttachment

open MeasureTheory Sampling Function
open scoped BigOperators unitInterval

universe u v
variable {n : ℕ} {V : Type u} [Fintype V] [DecidableEq V]
variable {Ω : Type v} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

abbrev CoreSpace (n : ℕ) (V : Type u) (Ω : Type v) :=
  Coordinates (n+3) V Ω × (Pair V → PairCompletion (n+1) Ω)

abbrev GlueSpace (n : ℕ) (V : Type u) (Ω : Type v) :=
  CoreSpace n V Ω × (AuxFace (n+3) (Vertex n V) → I)

def coreMeasure (μ : Measure Ω) (ν : V → Measure Ω) : Measure (CoreSpace n V Ω) :=
  (coordinateMeasureWith ν).prod (Measure.pi fun _ : Pair V => pairCompletionMeasure μ)

def glueMeasure (μ : Measure Ω) (ν : V → Measure Ω) : Measure (GlueSpace n V Ω) :=
  (coreMeasure μ ν).prod
    (Measure.pi fun _ : AuxFace (n+3) (Vertex n V) => (volume : Measure I))

instance coreMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (coreMeasure (n := n) μ ν) := by
  unfold coreMeasure
  infer_instance

instance glueMeasure_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    IsProbabilityMeasure (glueMeasure (n := n) μ ν) := by
  unfold glueMeasure
  infer_instance

def vertexLaw (μ : Measure Ω) (ν : V → Measure Ω) : Vertex n V → Measure Ω :=
  Sum.elim ν (fun _ => μ)

instance vertexLaw_probability (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] (j : Vertex n V) :
    IsProbabilityMeasure (vertexLaw μ ν j) := by
  cases j <;> dsimp [vertexLaw] <;> infer_instance

def blockCoordinates (x : CoreSpace n V Ω) :
    (Vertex n V → Ω) × (BlockFace n V → I) :=
  (Sum.elim x.1.1 (fun a => (x.2 a.1).1 a.2),
    Sum.elim x.1.2 (fun a => (x.2 a.1).2 a.2))

def glue (x : GlueSpace n V Ω) : Coordinates (n+3) (Vertex n V) Ω :=
  ((blockCoordinates x.1).1,
    fun s => Sum.elim (blockCoordinates x.1).2 x.2 (faceSelector s))

theorem measurePreserving_blockCoordinates (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (blockCoordinates (n := n) (V := V) (Ω := Ω)) (coreMeasure μ ν)
      ((Measure.pi (vertexLaw μ ν)).prod
        (Measure.pi fun _ : BlockFace n V => (volume : Measure I))) := by
  let μL := Measure.pi (fun _ : Fin (n+1) => μ)
  let auxC := Measure.pi (fun _ : AuxFace (n+3) (Fin (n+3)) => (volume : Measure I))
  let auxB := Measure.pi (fun _ : AuxFace (n+3) V => (volume : Measure I))
  have hspread := measurePreserving_arrowProdEquivProdArrow
    (Fin (n+1) → Ω) (AuxFace (n+3) (Fin (n+3)) → I) (Pair V)
    (fun _ => μL) (fun _ => auxC)
  have hshuffle := (measurePreserving_shuffle (Measure.pi ν) auxB
    (Measure.pi fun _ : Pair V => μL) (Measure.pi fun _ : Pair V => auxC)).comp
      ((MeasurePreserving.id ((Measure.pi ν).prod auxB)).prod hspread)
  have hvertex := (measurePreserving_sumPiEquivProdPi_symm (vertexLaw (n := n) μ ν)).comp
    ((MeasurePreserving.id (Measure.pi ν)).prod
      (measurePreserving_uncurry (fun (_ : Pair V) (_ : Fin (n+1)) => μ)))
  have haux := (measurePreserving_sumPiEquivProdPi_symm
    (fun _ : BlockFace n V => (volume : Measure I))).comp
      ((MeasurePreserving.id auxB).prod
        (measurePreserving_uncurry (fun (_ : Pair V) (_ : AuxFace (n+3) (Fin (n+3))) =>
          (volume : Measure I))))
  convert (hvertex.prod haux).comp hshuffle using 1 <;> rfl

/-- All coordinates in the enlarged host have exactly their intended joint law. -/
theorem measurePreserving_glue (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : V → Measure Ω) [∀ i, IsProbabilityMeasure (ν i)] :
    MeasurePreserving (glue (n := n) (V := V) (Ω := Ω)) (glueMeasure μ ν)
      (coordinateMeasureWith (vertexLaw μ ν)) := by
  let auxS := Measure.pi (fun _ : BlockFace n V => (volume : Measure I))
  let auxT := Measure.pi (fun _ : AuxFace (n+3) (Vertex n V) => (volume : Measure I))
  have hflat := (measurePreserving_prodAssoc (Measure.pi (vertexLaw μ ν)) auxS auxT).comp
    ((measurePreserving_blockCoordinates μ ν).prod (MeasurePreserving.id auxT))
  have haux := (measurePreserving_coordinateRestriction
    (fun _ : BlockFace n V ⊕ AuxFace (n+3) (Vertex n V) => (volume : Measure I))
    faceSelector).comp (measurePreserving_sumPiEquivProdPi_symm
      (fun _ : BlockFace n V ⊕ AuxFace (n+3) (Vertex n V) => (volume : Measure I)))
  convert ((MeasurePreserving.id (Measure.pi (vertexLaw μ ν))).prod haux).comp hflat using 1 <;> rfl

omit [Fintype V] [MeasurableSpace Ω] in
theorem restrict_glue_old (x : GlueSpace n V Ω) : restrict oldEmbedding (glue x) = x.1.1 := by
  apply Prod.ext
  · rfl
  · funext s
    change Sum.elim (blockCoordinates x.1).2 x.2 (faceSelector (mapAuxFace oldEmbedding s)) = _
    rw [faceSelector_old]
    rfl

omit [Fintype V] [MeasurableSpace Ω] in
/-- Each added edge sees its independent completion block, with exactly its
old pair coordinate overwritten by the shared coordinate of the base. -/
theorem restrict_glue_edge (x : GlueSpace n V Ω) (p : Pair V) :
    restrict (edgeEmbedding p) (glue x) =
      pairCoordinates (x.1.1.1 p.val.1) (x.1.1.1 p.val.2)
        (overwritePairCoordinate (x.1.1.2 (pairFace p)) (x.1.2 p)) := by
  apply Prod.ext
  · funext i
    refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun l => ?_) j) i <;> rfl
  · funext s
    change Sum.elim (blockCoordinates x.1).2 x.2
      (faceSelector (mapAuxFace (edgeEmbedding p) s)) =
        Function.update (x.1.2 p).2 (firstPairFace n) (x.1.1.2 (pairFace p)) s
    by_cases hs : s = firstPairFace n
    · subst s
      rw [faceSelector_pair, Function.update_self]
      rfl
    · rw [faceSelector_private p ⟨s, hs⟩, Function.update_of_ne hs]
      rfl

end SingletonTransfer.Structure.Hypergraphon.PairAttachment
