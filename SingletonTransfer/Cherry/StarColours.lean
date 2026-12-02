module

public import SingletonTransfer.Weighted.MaskSampling
public import SingletonTransfer.Palette.CompletionTensor
public import SingletonTransfer.Density.FaceSampling
public import SingletonTransfer.Hypergraph.TripleSlices

/-! Conditional sampling fixes exactly the pair colors incident with one centre. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Cherry

open WeightedKernel

universe u v
variable {V : Type u} {C : Type v} [Fintype V] [LinearOrder V]
  [Fintype C] [DecidableEq C]

def starFaces (v : V) : Finset (Face 2 V) := Finset.univ.filter fun p => v ∈ p.val

@[simp] theorem mem_starFaces (v : V) (p : Face 2 V) : p ∈ starFaces v ↔ v ∈ p.val := by
  simp only [starFaces,Finset.mem_filter,Finset.mem_univ,true_and]

def fixStar (v : V) (a x : Face 2 V → C) : Face 2 V → C := maskSample (starFaces v) a x

omit [Fintype V] [Fintype C] [DecidableEq C] in
theorem centre_mem_faceTuple_iff (e : Face 3 V) (i j : Fin 3) :
    e.val.orderEmbOfFin e.property i ∈ (KGraph.faceTuple e.val e.property j).val ↔ i ≠ j := by
  rw [KGraph.faceTuple_val,Finset.mem_erase]
  constructor
  · intro h hij
    exact h.1 (congrArg (e.val.orderEmbOfFin e.property) hij)
  · intro hij
    exact ⟨fun h => hij ((e.val.orderEmbOfFin e.property).injective h),
      e.val.orderEmbOfFin_mem e.property i⟩

omit [Fintype C] [DecidableEq C] in
theorem fixStar_faceTuple (e : Face 3 V) (i : Fin 3) (a x : Face 2 V → C) :
    fixStar (e.val.orderEmbOfFin e.property i) a x ∘ KGraph.faceTuple e.val e.property =
      Function.update (a ∘ KGraph.faceTuple e.val e.property) i
        (x (KGraph.faceTuple e.val e.property i)) := by
  funext j
  by_cases hji : j = i
  · subst j
    simp only [Function.comp_apply,fixStar,maskSample,mem_starFaces,centre_mem_faceTuple_iff,
      ne_eq,not_true_eq_false,ite_false,Function.update_self]
  · have hij : i ≠ j := Ne.symm hji
    simp only [Function.comp_apply,fixStar,maskSample,mem_starFaces,centre_mem_faceTuple_iff,
      Function.update_of_ne hji]
    exact ite_eq_left hij

omit [DecidableEq C] in
theorem mean_fixStar_tuple_lower (P : Palette 3 C) {μ : C → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) {d : ℝ} (hP : P.CompletionDegreeAtLeast μ d)
    (e : Face 3 V) (i : Fin 3) (a : Face 2 V → C) :
    d ≤ mean (piWeight (fun _ : Face 2 V => μ))
      (fun x => indicator P.tuples (fixStar (e.val.orderEmbOfFin e.property i) a x ∘
        KGraph.faceTuple e.val e.property)) := by
  simp_rw [fixStar_faceTuple]
  rw [mean_coordinate_lift (fun _ : Face 2 V => hμ) (KGraph.faceTuple e.val e.property i)
    (fun c => indicator P.tuples (Function.update (a ∘ KGraph.faceTuple e.val e.property) i c))]
  exact hP.tensorCompletion i _

theorem mean_fixStar_edge_lower (P : Palette 3 C) {μ : C → ℝ}
    (hμ : Palette.IsProbabilityWeight μ) {d : ℝ} (hP : P.CompletionDegreeAtLeast μ d)
    (v : V) (a : Face 2 V → C) (y : Fin 3 → V) (hy : Function.Injective y) (hyv : y 0 = v) :
    d ≤ mean (piWeight (fun _ : Face 2 V => μ))
      (fun x => indicator (P.graphOfFaceColours (fixStar v a x)).toPalette.tuples y) := by
  let e : Face 3 V := ⟨KGraph.tupleEdge y,KGraph.tupleEdge_card y hy⟩
  have hv : v ∈ e.val := by
    rw [← hyv]
    exact Finset.mem_image.mpr ⟨0,Finset.mem_univ _,rfl⟩
  let i := (e.val.orderIsoOfFin e.property).symm ⟨v,hv⟩
  have hi : e.val.orderEmbOfFin e.property i = v := by
    exact congrArg Subtype.val ((e.val.orderIsoOfFin e.property).apply_symm_apply ⟨v,hv⟩)
  have hp (x : Face 2 V → C) :
      indicator (P.graphOfFaceColours (fixStar v a x)).toPalette.tuples y =
        indicator P.tuples (fixStar v a x ∘ KGraph.faceTuple e.val e.property) := by
    have hmem : y ∈ (P.graphOfFaceColours (fixStar v a x)).toPalette.tuples ↔
        fixStar v a x ∘ KGraph.faceTuple e.val e.property ∈ P.tuples := by
      rw [KGraph.mem_toPalette]
      exact Palette.mem_graphOfFaceColours P (fixStar v a x) e.val e.property
    by_cases hc : fixStar v a x ∘ KGraph.faceTuple e.val e.property ∈ P.tuples
    · simp only [indicator,ite_eq_left hc,ite_eq_left (hmem.mpr hc)]
    · simp only [indicator,ite_eq_right hc,ite_eq_right (fun hm => hc (hmem.mp hm))]
  simp_rw [hp]
  rw [← hi]
  exact mean_fixStar_tuple_lower P hμ hP e i a

end SingletonTransfer.Cherry
