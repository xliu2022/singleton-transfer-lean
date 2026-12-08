module

public import SingletonTransfer.Structure.AnchorCrossRule
public import SingletonTransfer.Structure.AnchorDataTests
public import SingletonTransfer.Structure.ExtremalProfiles

/-! # The finite cross-part edit loss is controlled by one local edge test -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon SamplingProbability
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

variable {r q N : ℕ}

def freshFullEdge (r q : ℕ) : (freshGraph (q := q) (edgeGraph (r + 3))).edges :=
  freshEdge _ ⟨Finset.univ, Finset.mem_singleton_self _⟩

def crossTest (r q : ℕ)
    (bits : (freshGraph (q := q) (edgeGraph (r + 3))).edges ⊕ FreshPairIndex q (Fin (r + 3)) → Bool) : ℝ :=
  if freshWitness bits then
    tupleRuleError (if bits (Sum.inl (freshFullEdge r q)) = true then 1 else 0) (freshLabel bits)
  else 0

theorem crossTest_nonneg
    (bits : (freshGraph (q := q) (edgeGraph (r + 3))).edges ⊕ FreshPairIndex q (Fin (r + 3)) → Bool) :
    0 ≤ crossTest r q bits := by
  unfold crossTest
  split
  · exact tupleRuleError_nonneg _ _
  · exact le_refl 0

theorem crossTest_finite (G : KGraph (r + 3) (Fin N)) (θ : ℝ)
    (f : FreshVertex q (Fin (r + 3)) → Fin N) :
    crossTest r q (finiteThresholdBits (freshGraph (edgeGraph (r + 3)))
      (freshEndpoints q) G θ f) =
      if AnchorWitness G θ (fun j => f (Sum.inl (Sum.inl j)))
          (fun j => f (Sum.inl (Sum.inr j))) then
        tupleEdgeError G (anchorLabel G θ (fun j => f (Sum.inl (Sum.inl j))))
          (fun u => f (Sum.inr u)) else 0 := by
  have he : (if finiteThresholdBits (freshGraph (edgeGraph (r + 3)))
      (freshEndpoints q) G θ f (Sum.inl (freshFullEdge r q)) = true then (1 : ℝ) else 0) =
      if tupleEdge (fun u => f (Sum.inr u)) ∈ G.edges then 1 else 0 := by
    change (if decide ((Finset.univ.image Sum.inr).image f ∈ G.edges) = true then (1 : ℝ) else 0) = _
    simp only [Finset.image_image, Function.comp_def, decide_eq_true_eq, tupleEdge]
    by_cases h : Finset.univ.image (fun u => f (Sum.inr u)) ∈ G.edges <;> simp [h]
  unfold crossTest
  rw [freshWitness_finite, he]
  have hl : freshLabel (finiteThresholdBits (freshGraph (edgeGraph (r + 3)))
      (freshEndpoints q) G θ f) =
      (anchorLabel G θ (fun j => f (Sum.inl (Sum.inl j)))) ∘ (fun u => f (Sum.inr u)) := by
    funext u
    exact freshLabel_finite _ G θ f u
  rw [hl]
  rfl

theorem finiteLocalTest_cross (G : KGraph (r + 3) (Fin N)) (θ : ℝ) :
    finiteLocalTest (freshGraph (q := q) (edgeGraph (r + 3))) (freshEndpoints q) G θ (crossTest r q) =
      anchorWeightedLoss G θ (fun a : Fin q → Fin N =>
        finiteMean (tupleEdgeError G (anchorLabel G θ a))) := by
  rw [finiteLocalTest_eq_mean, anchorWeightedLoss_eq_mean]
  simp only [crossTest_finite]
  rw [finiteMean_sumArrow (fun (p : Vertex q → Fin N) (f : Fin (r + 3) → Fin N) =>
    if AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) then
      tupleEdgeError G (anchorLabel G θ (fun j => p (Sum.inl j))) f else 0)]
  calc
    _ = finiteMean (fun p : Vertex q → Fin N =>
        if AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) then
          finiteMean (tupleEdgeError G (anchorLabel G θ (fun j => p (Sum.inl j)))) else 0) := by
      congr 1
      funext p
      by_cases hp : AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) <;>
        simp only [hp, ite_true, ite_false, finiteMean_zero]
    _ = _ := finiteMean_equiv (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) (Fin N))
      (fun p => if AnchorWitness G θ p.1 p.2 then
        finiteMean (tupleEdgeError G (anchorLabel G θ p.1)) else 0)

theorem anchorWeightedEdit_le_crossTest (G : KGraph (r + 3) (Fin N)) (θ : ℝ) :
    anchorWeightedLoss G θ (fun a : Fin q → Fin N =>
      labeledEditDistance G (partitionJoin (anchorLabel G θ a) G)) ≤
      finiteLocalTest (freshGraph (q := q) (edgeGraph (r + 3)))
        (freshEndpoints q) G θ (crossTest r q) := by
  rw [finiteLocalTest_cross, anchorWeightedLoss_eq_mean, anchorWeightedLoss_eq_mean]
  apply finiteMean_mono
  intro p
  by_cases hp : AnchorWitness G θ p.1 p.2
  · simp only [ite_eq_left hp]
    exact labeledEditDistance_le_tupleErrorMean G (anchorLabel G θ p.1)
  · simp only [ite_eq_right hp, le_refl]

end SingletonTransfer.Structure.AnchorWitnessSampling
