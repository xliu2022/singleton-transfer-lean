module

public import SingletonTransfer.Structure.InducedProfileEdgeLaw
public import SingletonTransfer.Structure.InducedProfileProductLaw
public import SingletonTransfer.Structure.FiniteProjectiveRelabel
public import SingletonTransfer.Structure.FiniteMarginalIndependence

/-!
# Dissociation of the actual infinite random hypergraph

The infinite law constructed from a finite hom-density limit has independent
induced subgraphs on disjoint vertex sets.  Edges sharing vertices are not
asserted to be independent.  Both finite edge events and full infinite
induced arrays are treated by their actual product measurable structures.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.InducedProfile

open MeasureTheory ProbabilityTheory

variable {k : ℕ}

theorem infiniteGraphLaw_map_pair_restrict (p : HomProfile k)
    (hp : p ∈ limitProfiles k) (I J : Finset (EdgeIndex k)) :
    (infiniteGraphLaw p hp).map (fun x => (I.restrict x, J.restrict x)) =
      law p hp (fun A =>
        (readEdges I (restrict (supportEmbedding (Finset.subset_union_left (s₂ := J))) A),
         readEdges J (restrict (supportEmbedding (Finset.subset_union_right (s₁ := I))) A))) := by
  classical
  let r : (↑(I ∪ J) → Bool) → (I → Bool) × (J → Bool) :=
    fun x => (Finset.restrict₂ (π := fun _ : EdgeIndex k => Bool)
      (Finset.subset_union_left (s₁ := I) (s₂ := J)) x,
      Finset.restrict₂ (π := fun _ : EdgeIndex k => Bool)
        (Finset.subset_union_right (s₁ := I) (s₂ := J)) x)
  have hr : Measurable r :=
    (Measurable.of_eval (fun _ => measurable_pi_apply _)).prodMk
      (Measurable.of_eval (fun _ => measurable_pi_apply _))
  have hIJ : Measurable ((I ∪ J).restrict (π := fun _ => Bool)) :=
    .of_eval fun _ => measurable_pi_apply _
  have he : (fun x : EdgeIndex k → Bool => (I.restrict x, J.restrict x)) =
      r ∘ (I ∪ J).restrict := rfl
  rw [he, ← Measure.map_map hr hIJ, (infiniteGraphLaw_projective p hp) (I ∪ J)]
  change (law p hp (readEdges (I ∪ J))).map r = _
  rw [law_map p hp (readEdges (I ∪ J)) r hr]
  apply congrArg (law p hp)
  funext A
  dsimp only [Function.comp_def, r]
  rw [readEdges_restrict, readEdges_restrict]

/-- Actual finite edge observations are independent when their vertex
supports are disjoint. -/
theorem infiniteGraphLaw_indep_restrict (p : HomProfile k)
    (hp : p ∈ limitProfiles k) (I J : Finset (EdgeIndex k))
    (hd : Disjoint (support I) (support J)) :
    IndepFun (I.restrict (π := fun _ => Bool)) (J.restrict (π := fun _ => Bool))
      (infiniteGraphLaw p hp) := by
  classical
  have hi : Measurable (I.restrict (π := fun _ => Bool)) :=
    .of_eval fun _ => measurable_pi_apply _
  have hj : Measurable (J.restrict (π := fun _ => Bool)) :=
    .of_eval fun _ => measurable_pi_apply _
  apply (indepFun_iff_map_prod_eq_prod_map_map hi.aemeasurable hj.aemeasurable).mpr
  rw [infiniteGraphLaw_map_pair_restrict,
    (infiniteGraphLaw_projective p hp) I, (infiniteGraphLaw_projective p hp) J]
  apply law_prod_of_disjoint p hp
  intro u v huv
  have huv' : u.val = v.val := congrArg Subtype.val huv
  exact Finset.disjoint_left.mp hd u.property (huv' ▸ v.property)

universe u v
variable {V : Type u} {W : Type v}

/-- The entire induced array on a possibly infinite embedded vertex set. -/
def inducedArray (f : V ↪ ℕ) (x : EdgeIndex k → Bool) : Edge k V → Bool :=
  fun e => x (edgeMap f e)

theorem measurable_inducedArray (f : V ↪ ℕ) :
    Measurable (inducedArray (k := k) f) :=
  .of_eval fun _ => measurable_pi_apply _

private theorem support_map_edgeMap_mem_range (f : V ↪ ℕ)
    (I : Finset (Edge k V)) {x : ℕ}
    (hx : x ∈ support (I.map (edgeMap f))) : x ∈ Set.range f := by
  obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
  obtain ⟨e', _, rfl⟩ := Finset.mem_map.mp he
  obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hx
  exact ⟨v, hv⟩

/-- Dissociation for full induced subgraphs, including infinite vertex sets.
The only disjointness assumption concerns vertices, not merely edge labels. -/
theorem infiniteGraphLaw_indep_inducedArray (p : HomProfile k)
    (hp : p ∈ limitProfiles k) (f : V ↪ ℕ) (g : W ↪ ℕ)
    (hdisj : ∀ v w, f v ≠ g w) :
    IndepFun (inducedArray (k := k) f) (inducedArray (k := k) g)
      (infiniteGraphLaw p hp) := by
  classical
  apply indepFun_pi_of_finite_restrictions _ _
    (measurable_inducedArray f) (measurable_inducedArray g)
  intro I J
  have hd : Disjoint (support (I.map (edgeMap f))) (support (J.map (edgeMap g))) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    obtain ⟨v, hv⟩ := support_map_edgeMap_mem_range f I hx
    obtain ⟨w, hw⟩ := support_map_edgeMap_mem_range g J hy
    exact hdisj v w (hv.trans hw.symm)
  have h := infiniteGraphLaw_indep_restrict p hp
    (I.map (edgeMap f)) (J.map (edgeMap g)) hd
  have hc := h.comp (measurable_finiteCoordinateReindex (edgeMap f) I)
    (measurable_finiteCoordinateReindex (edgeMap g) J)
  exact hc

end SingletonTransfer.Structure.InducedProfile
