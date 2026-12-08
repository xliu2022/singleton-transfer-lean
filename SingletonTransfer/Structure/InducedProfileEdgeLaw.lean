module

public import SingletonTransfer.Structure.InducedProfileMeasure
public import SingletonTransfer.Structure.FiniteProjectiveExtension

/-!
# The actual projective family and infinite random graph of a limit profile

Coordinates are the genuine unordered k-element subsets of the natural
numbers. Each finite family is sampled on its own finite vertex support,
using the already proved induced graph law. No inverse representation
theorem is included in the construction.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory KGraph
open scoped BigOperators
attribute [local instance] Classical.propDecidable

variable {k : ℕ}

abbrev EdgeIndex (k : ℕ) := Edge k ℕ

def support (J : Finset (EdgeIndex k)) : Finset ℕ := J.biUnion Subtype.val

theorem edge_subset_support (J : Finset (EdgeIndex k)) (e : J) : e.val.val ⊆ support J := by
  intro x hx
  exact Finset.mem_biUnion.mpr ⟨e.val, e.property, hx⟩

theorem support_mono {I J : Finset (EdgeIndex k)} (h : J ⊆ I) : support J ⊆ support I := by
  intro x hx
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨e, h he, hx⟩

def supportEmbedding {I J : Finset (EdgeIndex k)} (h : J ⊆ I) : support J ↪ support I where
  toFun x := ⟨x.val, support_mono h x.property⟩
  inj' := fun _ _ hh => Subtype.ext (congrArg (fun z : support I => z.val) hh)

def liftEdge (V : Finset ℕ) (e : EdgeIndex k) (h : e.val ⊆ V) : Edge k V :=
  ⟨e.val.attach.map
      { toFun := fun x : e.val => (⟨x.val, h x.property⟩ : V)
        inj' := by
          intro x y hh
          apply Subtype.ext
          exact congrArg (fun z : V => z.val) hh },
    by simp only [Finset.card_map, Finset.card_attach, e.property]⟩

theorem edgeMap_liftEdge (V : Finset ℕ) (e : EdgeIndex k) (h : e.val ⊆ V) :
    edgeMap (Function.Embedding.subtype (· ∈ V)) (liftEdge V e h) = e := by
  apply Subtype.ext
  rw [edgeMap_val]
  dsimp only [liftEdge]
  rw [Finset.map_eq_image, Finset.image_image]
  exact Finset.attach_image_val

theorem edgeMap_supportEmbedding_liftEdge {I J : Finset (EdgeIndex k)}
    (h : J ⊆ I) (e : J) :
    edgeMap (supportEmbedding h) (liftEdge (support J) e.val (edge_subset_support J e)) =
      liftEdge (support I) e.val (edge_subset_support I ⟨e.val, h e.property⟩) := by
  apply (edgeMap (Function.Embedding.subtype (· ∈ support I))).injective
  rw [edgeMap_liftEdge]
  have he : edgeMap (Function.Embedding.subtype (· ∈ support I))
      (edgeMap (supportEmbedding h) (liftEdge (support J) e.val (edge_subset_support J e))) =
      edgeMap (Function.Embedding.subtype (· ∈ support J))
        (liftEdge (support J) e.val (edge_subset_support J e)) := by
    apply Subtype.ext
    simp only [edgeMap_val, Finset.image_image]
    rfl
  rw [he, edgeMap_liftEdge]

def readEdges (J : Finset (EdgeIndex k)) (A : Finset (Edge k (support J))) : J → Bool :=
  fun e => decide (liftEdge (support J) e.val (edge_subset_support J e) ∈ A)

theorem readEdges_restrict {I J : Finset (EdgeIndex k)} (h : J ⊆ I)
    (A : Finset (Edge k (support I))) :
    Finset.restrict₂ h (π := fun _ : EdgeIndex k => Bool) (readEdges I A) = readEdges J (restrict (supportEmbedding h) A) := by
  funext e
  change decide (liftEdge (support I) e.val (edge_subset_support I ⟨e.val, h e.property⟩) ∈ A) =
    decide (liftEdge (support J) e.val (edge_subset_support J e) ∈ restrict (supportEmbedding h) A)
  simp only [mem_restrict, edgeMap_supportEmbedding_liftEdge]

/-- The actual finite-coordinate distribution of a genuine limit profile. -/
def finiteEdgeLaw (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (J : Finset (EdgeIndex k)) : Measure (J → Bool) := law p hp (readEdges J)

instance finiteEdgeLaw_probability (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (J : Finset (EdgeIndex k)) : IsProbabilityMeasure (finiteEdgeLaw p hp J) := by
  unfold finiteEdgeLaw
  infer_instance

theorem finiteEdgeLaw_projective (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    IsProjectiveMeasureFamily (α := fun _ : EdgeIndex k => Bool) (finiteEdgeLaw p hp) := by
  intro I J h
  have hm : Measurable (Finset.restrict₂ h (π := fun _ => Bool)) :=
    .of_eval (fun e : J => measurable_pi_apply (⟨e.val, h e.property⟩ : I))
  change law p hp (readEdges J) = (law p hp (readEdges I)).map (Finset.restrict₂ h (π := fun _ : EdgeIndex k => Bool))
  rw [law_map p hp (readEdges I) (Finset.restrict₂ h (π := fun _ : EdgeIndex k => Bool)) hm]
  calc
    _ = law p hp (fun A => readEdges J (restrict (supportEmbedding h) A)) :=
      (law_restrict p hp (supportEmbedding h) (readEdges J)).symm
    _ = _ := congrArg (law p hp) (funext (fun A => (readEdges_restrict h A).symm))

/-- An actual probability law on all countably many unordered potential edges. -/
def infiniteGraphLaw (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    Measure (EdgeIndex k → Bool) := finiteProjectiveLimit (finiteEdgeLaw_projective p hp)

instance infiniteGraphLaw_probability (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    IsProbabilityMeasure (infiniteGraphLaw p hp) := by
  unfold infiniteGraphLaw
  infer_instance

theorem infiniteGraphLaw_projective (p : HomProfile k) (hp : p ∈ limitProfiles k) :
    IsProjectiveLimit (infiniteGraphLaw p hp) (finiteEdgeLaw p hp) :=
  finiteProjectiveLimit_isProjectiveLimit (finiteEdgeLaw_projective p hp)

theorem infiniteGraphLaw_cylinder (p : HomProfile k) (hp : p ∈ limitProfiles k)
    (J : Finset (EdgeIndex k)) (S : Set (J → Bool)) (hS : MeasurableSet S) :
    infiniteGraphLaw p hp (cylinder J S) =
      ENNReal.ofReal (expectation p (fun A => if readEdges J A ∈ S then (1 : ℝ) else 0)) := by
  rw [(infiniteGraphLaw_projective p hp).measure_cylinder J hS]
  exact law_apply p hp (readEdges J) S hS

end SingletonTransfer.Structure.InducedProfile
