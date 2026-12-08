module

public import SingletonTransfer.Structure.SamplingKernelRestriction
public import SingletonTransfer.Structure.SamplingAbsoluteContinuity
public import SingletonTransfer.Structure.StationarityRealization

/-! # Symmetric changes of the shared pair coordinates -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open scoped unitInterval

universe u v w

/-- A measurable symmetric sampler for the conditional law of one unordered pair. -/
structure PairSampler (Ω : Type u) [MeasurableSpace Ω] where
  value : Ω → Ω → I → I
  measurable_value : Measurable (fun p : (Ω × Ω) × I => value p.1.1 p.1.2 p.2)
  symmetric : ∀ x y u, value x y u = value y x u

variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]

omit [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V] in
theorem PairSampler.perm_pair (T : PairSampler Ω) (x : Fin 2 → Ω) (u : I) (perm : Equiv.Perm (Fin 2)) :
    T.value (x (perm 0)) (x (perm 1)) u = T.value (x 0) (x 1) u := by
  have hne : perm 0 ≠ perm 1 := perm.injective.ne Fin.zero_ne_one
  generalize h0 : perm 0 = a at *
  generalize h1 : perm 1 = b at *
  fin_cases a <;> fin_cases b <;> simp_all [T.symmetric]

omit [Fintype U] [DecidableEq U] [Fintype V] in
theorem PairSampler.eq_of_pair_enumeration (T : PairSampler Ω) (x : V → Ω) (u : I)
    (e f : Fin 2 ↪ V) (he : KGraph.tupleEdge e = KGraph.tupleEdge f) :
    T.value (x (e 0)) (x (e 1)) u = T.value (x (f 0)) (x (f 1)) u := by
  obtain ⟨perm, hp⟩ := KGraph.exists_perm_of_tupleEdge_eq e.injective he
  have h := T.perm_pair (x ∘ e) u perm
  dsimp only [Function.comp_apply] at h
  have h0 : e (perm 0) = f 0 := congrFun hp 0
  have h1 : e (perm 1) = f 1 := congrFun hp 1
  rw [h0, h1] at h
  exact h.symm

/-- Apply the conditional sampler to every shared pair coordinate and retain all other faces. -/
def PairSampler.transformCoordinates (T : PairSampler Ω) (x : Coordinates k V Ω) : Coordinates k V Ω :=
  (x.1, fun s => if h : s.val.card = 2 then
    T.value (x.1 (edgeEmbedding ⟨s.val, h⟩ 0))
      (x.1 (edgeEmbedding ⟨s.val, h⟩ 1)) (x.2 s) else x.2 s)

omit [Fintype V] [DecidableEq V] in
@[fun_prop]
theorem PairSampler.measurable_transformCoordinates (T : PairSampler Ω) :
    Measurable (T.transformCoordinates (k := k) (V := V)) := by
  apply measurable_fst.prodMk
  apply Measurable.of_eval
  intro s
  by_cases h : s.val.card = 2
  · simp only [dite_eq_left h]
    simpa only [Function.comp_def] using T.measurable_value.comp
      (show Measurable (fun x : Coordinates k V Ω =>
        ((x.1 (edgeEmbedding ⟨s.val, h⟩ 0), x.1 (edgeEmbedding ⟨s.val, h⟩ 1)), x.2 s)) from by fun_prop)
  · simpa only [dite_eq_right h, Function.comp_def] using
      ((measurable_pi_apply s).comp (measurable_snd : Measurable (fun x : Coordinates k V Ω => x.2)))

omit [Fintype U] [Fintype V] in
/-- Pair resampling commutes with restriction to any set of distinct labels. -/
theorem PairSampler.transformCoordinates_restrict (T : PairSampler Ω) (f : U ↪ V) (x : Coordinates k V Ω) :
    T.transformCoordinates (restrict f x) = restrict f (T.transformCoordinates x) := by
  classical
  apply Prod.ext
  · rfl
  · funext s
    by_cases hs : s.val.card = 2
    · have hm : (mapAuxFace f s).val.card = 2 := by simpa [mapAuxFace] using hs
      simp only [PairSampler.transformCoordinates, restrict, dite_eq_left hs, dite_eq_left hm]
      let e : Fin 2 ↪ U := edgeEmbedding ⟨s.val, hs⟩
      let d : Fin 2 ↪ V := edgeEmbedding ⟨(mapAuxFace f s).val, hm⟩
      apply T.eq_of_pair_enumeration x.1 (x.2 (mapAuxFace f s)) (e.trans f) d
      change KGraph.tupleEdge (f ∘ e) = KGraph.tupleEdge d
      rw [KGraph.tupleEdge_comp]
      simp only [e, d, tupleEdge_edgeEmbedding, mapAuxFace, Finset.map_eq_image]
    · have hm : ¬(mapAuxFace f s).val.card = 2 := by simpa [mapAuxFace] using hs
      simp only [PairSampler.transformCoordinates, restrict, dite_eq_right hs, dite_eq_right hm]

/-- The changed sampling law is realized by an actual symmetric hypergraphon. -/
def pairTransform (W : Hypergraphon k Ω) (T : PairSampler Ω) : Hypergraphon k Ω where
  value := W.value ∘ T.transformCoordinates
  measurable_value := W.measurable_value.comp T.measurable_transformCoordinates
  nonneg x := W.nonneg _
  le_one x := W.le_one _
  symmetric perm x := by
    dsimp only [Function.comp_apply]
    rw [T.transformCoordinates_restrict, W.symmetric]

omit [Fintype V] in
/-- Every homomorphism integrand is changed by the same shared-coordinate transformation. -/
theorem homIntegrand_pairTransform (W : Hypergraphon k Ω) (T : PairSampler Ω)
    (G : KGraph k V) (x : Coordinates k V Ω) :
    (W.pairTransform T).homIntegrand G x = W.homIntegrand G (T.transformCoordinates x) := by
  apply Finset.prod_congr rfl
  intro e _
  change W.value (T.transformCoordinates (restrict (edgeEmbedding _) x)) =
    W.value (restrict (edgeEmbedding _) (T.transformCoordinates x))
  rw [T.transformCoordinates_restrict]

end SingletonTransfer.Structure.Hypergraphon
