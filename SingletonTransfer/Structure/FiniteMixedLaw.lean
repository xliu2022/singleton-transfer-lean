module

public import SingletonTransfer.Structure.FiniteMixedPowers
public import SingletonTransfer.Structure.SamplingMomentAttachments
public import Mathlib.Probability.Distributions.Uniform
public import Mathlib.Probability.ProbabilityMassFunction.Integrals
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Actual joint laws of finite edge indicators and pair degrees

The sampling law is uniform on all maps of the original labels, so repeated
sampled vertices are included.  Each observable lies in the compact unit
cube.  Its monomial integrals are the finite mixed moments already counted.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

attribute [local instance] Classical.propDecidable

theorem normalizedPairDegree_le_one {m N : ℕ} (G : KGraph (m + 2) (Fin N))
    (hN : 0 < N) (x y : Fin N) : normalizedPairDegree G x y ≤ 1 := by
  have hc := Finset.card_le_card
    (Finset.subset_univ (pairLink G x y).toPalette.tuples)
  rw [card_pairLink_toPalette_all] at hc
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hc
  have hc' : (m.factorial : ℝ) * pairCodegree G x y ≤ (N : ℝ) ^ m := by
    exact_mod_cast hc
  have hp : 0 < (N : ℝ) ^ m := pow_pos (Nat.cast_pos.mpr hN) _
  simpa only [normalizedPairDegree, Nat.add_sub_cancel_right, Fintype.card_fin,
    div_mul_eq_mul_div] using (div_le_one hp).mpr hc'

end SingletonTransfer.KGraph

namespace SingletonTransfer.Structure

open KGraph MeasureTheory Hypergraphon
open scoped BigOperators unitInterval

universe u v
attribute [local instance] Classical.propDecidable

variable {r N : ℕ} {V : Type u} {T : Type v}
  [Fintype V] [Fintype T] [DecidableEq V] [DecidableEq T]

omit [Fintype V] [Fintype T] [DecidableEq T] in
/-- Extend the exponents of the chosen edge coordinates to all finite sets. -/
def mixedEdgeExponent (A : KGraph (r + 3) V) (powers : A.edges ⊕ T → ℕ)
    (e : Finset V) : ℕ := if he : e ∈ A.edges then powers (Sum.inl ⟨e, he⟩) else 0

/-- The genuine sampled finite array, including collisions of sampled labels. -/
def finiteMixedArray (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (G : KGraph (r + 3) (Fin N)) (hN : 0 < N) (f : V → Fin N) : A.edges ⊕ T → I
  | Sum.inl e => ⟨if e.val.image f ∈ G.edges then 1 else 0, by split <;> norm_num⟩
  | Sum.inr i => ⟨normalizedPairDegree G (f (endpoints i).val.1) (f (endpoints i).val.2),
      normalizedPairDegree_nonneg _ _ _, normalizedPairDegree_le_one G hN _ _⟩

omit [Fintype T] [DecidableEq V] [DecidableEq T] in
@[fun_prop]
theorem measurable_finiteMixedArray (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (G : KGraph (r + 3) (Fin N)) (hN : 0 < N) :
    Measurable (finiteMixedArray A endpoints G hN) := measurable_of_finite _

/-- Push forward the uniform law on all vertex maps to the compact observable cube. -/
def finiteMixedLaw (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (G : KGraph (r + 3) (Fin N)) (hN : 0 < N) : ProbabilityMeasure (A.edges ⊕ T → I) := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  exact (PMF.uniformOfFintype (V → Fin N)).toMeasure.toProbabilityMeasure.map
    (finiteMixedArray A endpoints G hN)

/-- A harmless definition at zero host order permits sequence statements
with only the paper's assumption that the orders tend to infinity. -/
def finiteMixedLawTotal (A : KGraph (r + 3) V) (endpoints : T → MomentAttachment.Pair V)
    (G : KGraph (r + 3) (Fin N)) : ProbabilityMeasure (A.edges ⊕ T → I) :=
  if hN : 0 < N then finiteMixedLaw A endpoints G hN
  else (Measure.dirac (fun _ : A.edges ⊕ T => (0 : I))).toProbabilityMeasure

omit [Fintype T] [DecidableEq T] in
theorem finiteMixedLawTotal_pos (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (G : KGraph (r + 3) (Fin N)) (hN : 0 < N) :
    finiteMixedLawTotal A endpoints G = finiteMixedLaw A endpoints G hN := by
  simp only [finiteMixedLawTotal, dite_eq_left hN]

omit [Fintype V] [DecidableEq T] in
theorem finiteMixedArray_monomial (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (G : KGraph (r + 3) (Fin N)) (hN : 0 < N)
    (powers : A.edges ⊕ T → ℕ) (f : V → Fin N) :
    (∏ i : A.edges ⊕ T, (finiteMixedArray A endpoints G hN f i : ℝ) ^ powers i) =
      (∏ e ∈ A.edges, (if e.image f ∈ G.edges then (1 : ℝ) else 0) ^
        mixedEdgeExponent A powers e) *
      ∏ i : T, normalizedPairDegree G (f (endpoints i).val.1) (f (endpoints i).val.2) ^
        powers (Sum.inr i) := by
  rw [Fintype.prod_sum_type]
  change (∏ e : A.edges, (if e.val.image f ∈ G.edges then (1 : ℝ) else 0) ^
      powers (Sum.inl e)) * _ = _
  congr 1
  calc
    _ = ∏ e : A.edges, (if e.val.image f ∈ G.edges then (1 : ℝ) else 0) ^
        mixedEdgeExponent A powers e.val := by
      apply Finset.prod_congr rfl
      intro e _
      simp only [mixedEdgeExponent, dite_eq_left e.property]
    _ = _ := Finset.prod_coe_sort A.edges
      (fun e => (if e.image f ∈ G.edges then (1 : ℝ) else 0) ^ mixedEdgeExponent A powers e)

omit [DecidableEq T] in
/-- Every monomial integral of the actual finite law is the corresponding exact finite moment. -/
theorem integral_monomial_finiteMixedLaw (A : KGraph (r + 3) V)
    (endpoints : T → MomentAttachment.Pair V) (G : KGraph (r + 3) (Fin N)) (hN : 0 < N)
    (powers : A.edges ⊕ T → ℕ) :
    (∫ x : A.edges ⊕ T → I, ∏ i, (x i : ℝ) ^ powers i
      ∂(finiteMixedLaw A endpoints G hN : Measure (A.edges ⊕ T → I))) =
      finiteMixedMoment A (mixedEdgeExponent A powers)
        (fun i => (endpoints i).val.1) (fun i => (endpoints i).val.2)
        (fun i => powers (Sum.inr i)) G := by
  let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hm : Measurable (fun x : A.edges ⊕ T → I => ∏ i, (x i : ℝ) ^ powers i) := by
    fun_prop
  unfold finiteMixedLaw
  change (∫ x, (∏ i, (x i : ℝ) ^ powers i)
    ∂(PMF.uniformOfFintype (V → Fin N)).toMeasure.map (finiteMixedArray A endpoints G hN)) = _
  rw [integral_map_of_stronglyMeasurable (measurable_finiteMixedArray A endpoints G hN)
    hm.stronglyMeasurable, PMF.integral_eq_sum]
  simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, ENNReal.toReal_pow,
    ENNReal.toReal_natCast, smul_eq_mul, finiteMixedArray_monomial, inv_mul_eq_div]
  rw [← Finset.sum_div]
  rfl

end SingletonTransfer.Structure
