module

public import SingletonTransfer.Structure.SamplingDisjointGraph
public import SingletonTransfer.Structure.SamplingKernelRelabel
public import SingletonTransfer.Structure.SamplingCoordinateBlocks

/-!
# Independent disjoint vertex blocks in actual kernel sampling

Restrictions to disjoint vertex blocks use disjoint collections of all proper
faces. Their joint law is the product of the two complete coordinate laws.
Consequently two disjoint source graphs have the product homomorphism density.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling KGraph Function
open scoped unitInterval BigOperators

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
attribute [local instance] Classical.propDecidable

omit [Fintype U] [Fintype V] in
theorem inl_image_ne_inr_image {a : Finset U} (ha : a.Nonempty) (b : Finset V) :
    a.image (Sum.inl : U → U ⊕ V) ≠ b.image Sum.inr := by
  intro h
  obtain ⟨v, hv⟩ := ha
  have hm : Sum.inl v ∈ b.image (Sum.inr : V → U ⊕ V) :=
    h ▸ Finset.mem_image.mpr ⟨v, hv, rfl⟩
  obtain ⟨_, _, he⟩ := Finset.mem_image.mp hm
  cases he

/-- Faces lying wholly in either block form an injective coordinate subfamily. -/
def disjointFaceEmbedding : AuxFace k U ⊕ AuxFace k V ↪ AuxFace k (U ⊕ V) where
  toFun := Sum.elim (mapAuxFace Function.Embedding.inl) (mapAuxFace Function.Embedding.inr)
  inj' := by
    intro s t h
    cases s with
    | inl s =>
      cases t with
      | inl t => exact congrArg Sum.inl (mapAuxFace_injective Function.Embedding.inl h)
      | inr t =>
        have he := congrArg Subtype.val h
        change s.val.map Function.Embedding.inl = t.val.map Function.Embedding.inr at he
        simp only [Finset.map_eq_image] at he
        exact (inl_image_ne_inr_image (Finset.card_pos.mp (by omega : 0 < s.val.card)) t.val he).elim
    | inr s =>
      cases t with
      | inl t =>
        have he := congrArg Subtype.val h
        change s.val.map Function.Embedding.inr = t.val.map Function.Embedding.inl at he
        simp only [Finset.map_eq_image] at he
        exact (inl_image_ne_inr_image (Finset.card_pos.mp (by omega : 0 < t.val.card)) s.val he.symm).elim
      | inr t => exact congrArg Sum.inr (mapAuxFace_injective Function.Embedding.inr h)

/-- The two actual restrictions are independent, including every shared face inside a block. -/
theorem measurePreserving_disjoint_restrictions (μ : Measure Ω) [IsProbabilityMeasure μ] :
    MeasurePreserving (fun x : Coordinates k (U ⊕ V) Ω =>
      (restrict Function.Embedding.inl x, restrict Function.Embedding.inr x))
      (coordinateMeasure μ) ((coordinateMeasure (V := U) μ).prod
        (coordinateMeasure (V := V) μ)) := by
  have hvertex := measurePreserving_sumPiEquivProdPi (fun _ : U ⊕ V => μ)
  have hface := (measurePreserving_sumPiEquivProdPi
    (fun _ : AuxFace k U ⊕ AuxFace k V => (volume : Measure I))).comp
      (measurePreserving_coordinateRestriction
        (fun _ : AuxFace k (U ⊕ V) => (volume : Measure I)) disjointFaceEmbedding)
  exact (measurePreserving_shuffle (Measure.pi (fun _ : U => μ))
    (Measure.pi (fun _ : V => μ))
    (Measure.pi (fun _ : AuxFace k U => (volume : Measure I)))
    (Measure.pi (fun _ : AuxFace k V => (volume : Measure I)))).comp (hvertex.prod hface)

def disjointEdgeEquiv (hk : 0 < k) (A : KGraph k U) (B : KGraph k V) :
    (A.edges ⊕ B.edges) ≃ (A.disjointSum B).edges :=
  Equiv.ofBijective
    (Sum.elim
      (fun e => (⟨e.val.image Sum.inl,
        (mem_edges_disjointSum A B _).mpr (Or.inl ⟨e.val, e.property, rfl⟩)⟩))
      (fun e => (⟨e.val.image Sum.inr,
        (mem_edges_disjointSum A B _).mpr (Or.inr ⟨e.val, e.property, rfl⟩)⟩))) (by
    constructor
    · intro s t h
      cases s with
      | inl s =>
        cases t with
        | inl t => exact congrArg Sum.inl (Subtype.ext
            (Finset.image_injective Sum.inl_injective (congrArg Subtype.val h)))
        | inr t => exact (inl_image_ne_inr_image
            (Finset.card_pos.mp ((A.uniform _ s.property).symm ▸ hk)) t.val
              (congrArg Subtype.val h)).elim
      | inr s =>
        cases t with
        | inl t => exact (inl_image_ne_inr_image
            (Finset.card_pos.mp ((A.uniform _ t.property).symm ▸ hk)) s.val
              (congrArg Subtype.val h).symm).elim
        | inr t => exact congrArg Sum.inr (Subtype.ext
            (Finset.image_injective Sum.inr_injective (congrArg Subtype.val h)))
    · intro e
      rcases (mem_edges_disjointSum A B e.val).mp e.property with
        ⟨a, ha, he⟩ | ⟨b, hb, he⟩
      · exact ⟨Sum.inl ⟨a, ha⟩, Subtype.ext he⟩
      · exact ⟨Sum.inr ⟨b, hb⟩, Subtype.ext he⟩)

omit [Fintype U] [Fintype V] in
theorem homIntegrand_disjointSum (hk : 0 < k) (W : Hypergraphon k Ω)
    (A : KGraph k U) (B : KGraph k V) (x : Coordinates k (U ⊕ V) Ω) :
    W.homIntegrand (A.disjointSum B) x =
      W.homIntegrand A (restrict Function.Embedding.inl x) *
        W.homIntegrand B (restrict Function.Embedding.inr x) := by
  unfold homIntegrand
  rw [← (disjointEdgeEquiv hk A B).prod_comp, Fintype.prod_sum_type]
  congr 1 <;> apply Finset.prod_congr rfl
  · intro e _
    rw [edgeValue_restrict]
    congr 1
    apply Subtype.ext
    change e.val.image Sum.inl = e.val.map Function.Embedding.inl
    exact (Finset.map_eq_image Function.Embedding.inl e.val).symm
  · intro e _
    rw [edgeValue_restrict]
    congr 1
    apply Subtype.ext
    change e.val.image Sum.inr = e.val.map Function.Embedding.inr
    exact (Finset.map_eq_image Function.Embedding.inr e.val).symm

/-- Disjoint source graphs multiply under the actual kernel sampling law. -/
theorem homDensity_disjointSum (hk : 0 < k) (W : Hypergraphon k Ω)
    (A : KGraph k U) (B : KGraph k V) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homDensity μ (A.disjointSum B) = W.homDensity μ A * W.homDensity μ B := by
  have hm := measurePreserving_disjoint_restrictions (k := k) (U := U) (V := V) μ
  have hf : Measurable (fun p : Coordinates k U Ω × Coordinates k V Ω =>
      W.homIntegrand A p.1 * W.homIntegrand B p.2) :=
    ((W.measurable_homIntegrand A).comp measurable_fst).mul
      ((W.measurable_homIntegrand B).comp measurable_snd)
  have he := integral_map_of_stronglyMeasurable
    (μ := coordinateMeasure (k := k) (V := U ⊕ V) μ) hm.measurable hf.stronglyMeasurable
  rw [hm.map_eq, integral_prod_mul] at he
  simpa only [homDensity, homIntegrand_disjointSum hk] using he.symm

omit [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V] in
theorem homDensity_disjointTest (hk : 0 < k) (W : Hypergraphon k Ω)
    (A B : FiniteGraph k) (μ : Measure Ω) [IsProbabilityMeasure μ] :
    W.homDensity μ (disjointTest A B).2 = W.homDensity μ A.2 * W.homDensity μ B.2 := by
  change W.homDensity μ ((A.2.disjointSum B.2).relabel finSumFinEquiv) = _
  rw [homDensity_relabel, homDensity_disjointSum hk]

end SingletonTransfer.Structure.Hypergraphon
