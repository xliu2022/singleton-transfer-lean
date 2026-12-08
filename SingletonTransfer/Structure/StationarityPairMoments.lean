module

public import SingletonTransfer.Structure.StationarityPairDensityFormula
public import SingletonTransfer.Structure.HypergraphonConditionalPair
public import Mathlib.Logic.Equiv.Fintype

/-!
# Exchangeability of actual pair-law variation coefficients

Pair coordinates are relabelled together with their endpoints and all other
proper faces.  Symmetry makes every two-face coefficient identical; all other
face coefficients are zero.  Their sum therefore has the exact binomial factor.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Function
open scoped BigOperators unitInterval

universe u v w
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]
variable {U : Type v} {V : Type w} [DecidableEq U] [DecidableEq V]

omit [MeasurableSpace Ω] [DecidableEq U] [DecidableEq V] in
theorem symmetric_pairFunction_perm (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u) (x : Fin 2 → Ω) (u : I)
    (perm : Equiv.Perm (Fin 2)) :
    a (x (perm 0)) (x (perm 1)) u = a (x 0) (x 1) u := by
  have hne : perm 0 ≠ perm 1 := perm.injective.ne Fin.zero_ne_one
  have hswap := hasym (x 1) (x 0) u
  generalize h0 : perm 0 = i at *
  generalize h1 : perm 1 = j at *
  fin_cases i <;> fin_cases j <;> simp_all

omit [MeasurableSpace Ω] [DecidableEq U] in
theorem symmetric_pairFunction_eq_of_enumeration (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u) (x : V → Ω) (u : I)
    (e f : Fin 2 ↪ V) (he : KGraph.tupleEdge e = KGraph.tupleEdge f) :
    a (x (e 0)) (x (e 1)) u = a (x (f 0)) (x (f 1)) u := by
  obtain ⟨perm, hp⟩ := KGraph.exists_perm_of_tupleEdge_eq e.injective he
  have h := symmetric_pairFunction_perm a hasym (x ∘ e) u perm
  dsimp only [Function.comp_apply] at h
  have h0 : e (perm 0) = f 0 := congrFun hp 0
  have h1 : e (perm 1) = f 1 := congrFun hp 1
  rw [h0, h1] at h
  exact h.symm

omit [MeasurableSpace Ω] in
/-- Restriction transports the shared pair coordinate along with its endpoints. -/
theorem pairFacePerturbation_restrict (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u) (f : U ↪ V)
    (x : Coordinates k V Ω) (s : AuxFace k U) :
    pairFacePerturbation a (restrict f x).1 s ((restrict f x).2 s) =
      pairFacePerturbation a x.1 (mapAuxFace f s) (x.2 (mapAuxFace f s)) := by
  classical
  by_cases hs : s.val.card = 2
  · have hm : (mapAuxFace f s).val.card = 2 := by simpa [mapAuxFace] using hs
    simp only [pairFacePerturbation, restrict, dite_eq_left hs, dite_eq_left hm]
    let e : Fin 2 ↪ U := edgeEmbedding ⟨s.val, hs⟩
    let d : Fin 2 ↪ V := edgeEmbedding ⟨(mapAuxFace f s).val, hm⟩
    apply symmetric_pairFunction_eq_of_enumeration a hasym x.1
      (x.2 (mapAuxFace f s)) (e.trans f) d
    change KGraph.tupleEdge (f ∘ e) = KGraph.tupleEdge d
    rw [KGraph.tupleEdge_comp]
    simp only [e, d, tupleEdge_edgeEmbedding, mapAuxFace, Finset.map_eq_image]
  · have hm : ¬(mapAuxFace f s).val.card = 2 := by simpa [mapAuxFace] using hs
    simp only [pairFacePerturbation, dite_eq_right hs, dite_eq_right hm]

def pairFaceMoment (W : Hypergraphon k Ω) (μ : Measure Ω) (a : Ω → Ω → I → ℝ)
    (s : AuxFace k (Fin k)) : ℝ :=
  ∫ x, W.value x * pairFacePerturbation a x.1 s (x.2 s) ∂coordinateMeasure μ

theorem pairFaceMoment_map_perm (W : Hypergraphon k Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u)
    (perm : Equiv.Perm (Fin k)) (s : AuxFace k (Fin k)) :
    W.pairFaceMoment μ a (mapAuxFace perm.toEmbedding s) = W.pairFaceMoment μ a s := by
  have he (x : Coordinates k (Fin k) Ω) :
      W.value (restrict perm.toEmbedding x) *
        pairFacePerturbation a (restrict perm.toEmbedding x).1 s
          ((restrict perm.toEmbedding x).2 s) =
      W.value x * pairFacePerturbation a x.1 (mapAuxFace perm.toEmbedding s)
        (x.2 (mapAuxFace perm.toEmbedding s)) := by
    rw [W.symmetric, pairFacePerturbation_restrict a hasym]
  have hi := integral_restrict_equiv perm μ
    (fun x : Coordinates k (Fin k) Ω => W.value x * pairFacePerturbation a x.1 s (x.2 s))
  simpa only [he, pairFaceMoment] using hi

theorem pairFaceMoment_eq_of_card_eq (W : Hypergraphon k Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u)
    (s t : AuxFace k (Fin k)) (hcard : s.val.card = t.val.card) :
    W.pairFaceMoment μ a s = W.pairFaceMoment μ a t := by
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq s.val t.val hcard
  have he : mapAuxFace perm.toEmbedding s = t := Subtype.ext hperm
  simpa only [he] using (W.pairFaceMoment_map_perm μ a hasym perm s).symm

variable {n : ℕ}

omit [MeasurableSpace Ω] [DecidableEq U] [DecidableEq V] in
theorem pairFacePerturbation_firstPairFace (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u)
    (x : Fin (n + 3) → Ω) (u : I) :
    pairFacePerturbation a x (firstPairFace n) u = a (x 0) (x 1) u := by
  have hc : (firstPairFace n).val.card = 2 := by
    simp [firstPairFace]
  simp only [pairFacePerturbation, dite_eq_left hc]
  let e : Fin 2 ↪ Fin (n + 3) := Fin.castLEEmb (by omega)
  have he0 : e 0 = 0 := by apply Fin.ext; simp [e]
  have he1 : e 1 = 1 := by apply Fin.ext; simp [e]
  have he : KGraph.tupleEdge e = (firstPairFace n).val := by
    simp only [KGraph.tupleEdge, Finset.univ_fin2, Finset.image_insert,
      Finset.image_singleton, he0, he1, firstPairFace]
  have h := symmetric_pairFunction_eq_of_enumeration a hasym x u
    (edgeEmbedding ⟨(firstPairFace n).val, hc⟩) e
    (by rw [tupleEdge_edgeEmbedding, he])
  simpa only [he0, he1] using h

omit [MeasurableSpace Ω] [DecidableEq U] [DecidableEq V] in
/-- There are exactly `choose k 2` shared pair coordinates among the proper faces. -/
theorem card_pairFaces :
    ((Finset.univ : Finset (AuxFace (n + 3) (Fin (n + 3)))).filter
      (fun s => s.val.card = 2)).card = (n + 3).choose 2 := by
  classical
  have hc :
      ((Finset.univ : Finset (AuxFace (n + 3) (Fin (n + 3)))).filter
        (fun s => s.val.card = 2)).card =
      ((Finset.univ : Finset (Fin (n + 3))).powersetCard 2).card := by
    apply Finset.card_bij (fun s _ => s.val)
    · intro s hs
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩
    · intro s _ t _ h
      exact Subtype.ext h
    · intro e he
      have hec := (Finset.mem_powersetCard.mp he).2
      refine ⟨⟨e, by constructor <;> omega⟩, ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hec
  simpa only [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin] using hc

/-- The exact first-variation sum over all proper faces is the number of
pairs times the first-pair moment.  Faces of every larger size contribute zero. -/
theorem sum_pairFaceMoment (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u) :
    (∑ s : AuxFace (n + 3) (Fin (n + 3)), W.pairFaceMoment μ a s) =
      ((n + 3).choose 2 : ℝ) *
        ∫ x : Coordinates (n + 3) (Fin (n + 3)) Ω,
          W.value x * a (x.1 0) (x.1 1) (x.2 (firstPairFace n)) ∂coordinateMeasure μ := by
  classical
  have hc : (firstPairFace n).val.card = 2 := by
    simp [firstPairFace]
  have hz (s : AuxFace (n + 3) (Fin (n + 3))) (hs : s.val.card ≠ 2) :
      W.pairFaceMoment μ a s = 0 := by
    simp only [pairFaceMoment, pairFacePerturbation, dite_eq_right hs, mul_zero, integral_zero]
  have he (s : AuxFace (n + 3) (Fin (n + 3))) :
      W.pairFaceMoment μ a s = if s.val.card = 2 then
        W.pairFaceMoment μ a (firstPairFace n) else 0 := by
    by_cases hs : s.val.card = 2
    · rw [ite_eq_left hs]
      exact W.pairFaceMoment_eq_of_card_eq μ a hasym s (firstPairFace n) (hs.trans hc.symm)
    · rw [ite_eq_right hs, hz s hs]
  calc
    _ = ∑ s : AuxFace (n + 3) (Fin (n + 3)), if s.val.card = 2 then
        W.pairFaceMoment μ a (firstPairFace n) else 0 := by
      apply Finset.sum_congr rfl
      intro s _
      exact he s
    _ = _ := by
      rw [← Finset.sum_filter, Finset.sum_const, card_pairFaces]
      simp only [nsmul_eq_mul, pairFaceMoment, pairFacePerturbation_firstPairFace a hasym]

/-- Unbundled version directly matching the coefficient of the actual
pair-law density polynomial. -/
theorem sum_integral_pairFacePerturbation (W : Hypergraphon (n + 3) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (a : Ω → Ω → I → ℝ)
    (hasym : ∀ x y u, a x y u = a y x u) :
    (∑ s : AuxFace (n + 3) (Fin (n + 3)),
      ∫ x : Coordinates (n + 3) (Fin (n + 3)) Ω,
        W.value x * pairFacePerturbation a x.1 s (x.2 s) ∂coordinateMeasure μ) =
      ((n + 3).choose 2 : ℝ) *
        ∫ x : Coordinates (n + 3) (Fin (n + 3)) Ω,
          W.value x * a (x.1 0) (x.1 1) (x.2 (firstPairFace n)) ∂coordinateMeasure μ :=
  W.sum_pairFaceMoment μ a hasym

end SingletonTransfer.Structure.Hypergraphon
