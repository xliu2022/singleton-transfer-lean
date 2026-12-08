module

public import SingletonTransfer.Structure.AnchorAverages
public import SingletonTransfer.Structure.KernelJoinLabelTests

/-!
# The root-size loss is an exact two-fresh-vertex test

Conditional on an anchor tuple, two independent fresh vertices give the
square of the centered actual root fraction.  No asymptotic counting error
occurs in this part of the recovery loss.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon SamplingProbability MeasureTheory Filter
open scoped BigOperators Topology unitInterval
attribute [local instance] Classical.propDecidable

variable {r q N : ℕ}

def rootSizeTest (r q : ℕ) (i : Fin q) (w : ℝ)
    (bits : (KGraph.empty (r + 3) (FreshVertex q (Fin 2))).edges ⊕ FreshPairIndex q (Fin 2) → Bool) : ℝ :=
  if freshWitness bits then
    ((if freshLabel bits 0 = some i then 1 else 0) - w) *
    ((if freshLabel bits 1 = some i then 1 else 0) - w)
  else 0

theorem rootSizeTest_finite (G : KGraph (r + 3) (Fin N)) (θ w : ℝ) (i : Fin q)
    (f : FreshVertex q (Fin 2) → Fin N) :
    rootSizeTest r q i w (finiteThresholdBits (KGraph.empty (r + 3) (FreshVertex q (Fin 2)))
      (freshEndpoints q) G θ f) =
      if AnchorWitness G θ (fun j => f (Sum.inl (Sum.inl j)))
          (fun j => f (Sum.inl (Sum.inr j))) then
        ((if anchorLabel G θ (fun j => f (Sum.inl (Sum.inl j))) (f (Sum.inr 0)) = some i then 1 else 0) - w) *
        ((if anchorLabel G θ (fun j => f (Sum.inl (Sum.inl j))) (f (Sum.inr 1)) = some i then 1 else 0) - w)
      else 0 := by
  simp only [rootSizeTest, freshWitness_finite, freshLabel_finite]

theorem finiteLocalTest_rootSize (G : KGraph (r + 3) (Fin N)) (hN : 0 < N)
    (θ w : ℝ) (i : Fin q) :
    finiteLocalTest (KGraph.empty (r + 3) (FreshVertex q (Fin 2)))
      (freshEndpoints q) G θ (rootSizeTest r q i w) =
      anchorWeightedLoss G θ (fun a : Fin q → Fin N =>
        (((anchorRootSet G θ a i).card : ℝ) / N - w) ^ 2) := by
  rw [finiteLocalTest_eq_mean, anchorWeightedLoss_eq_mean]
  simp only [rootSizeTest_finite]
  rw [finiteMean_sumArrow (fun (p : Vertex q → Fin N) (x : Fin 2 → Fin N) =>
    if AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) then
      ((if anchorLabel G θ (fun j => p (Sum.inl j)) (x 0) = some i then 1 else 0) - w) *
      ((if anchorLabel G θ (fun j => p (Sum.inl j)) (x 1) = some i then 1 else 0) - w)
    else 0)]
  calc
    _ = finiteMean (fun p : Vertex q → Fin N =>
        if AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) then
          (((anchorRootSet G θ (fun j => p (Sum.inl j)) i).card : ℝ) / N - w) ^ 2 else 0) := by
      congr 1
      funext p
      by_cases hp : AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j))
      · simp only [ite_eq_left hp]
        exact finiteMean_pair_centered_labelFiber hN (anchorLabel G θ (fun j => p (Sum.inl j))) i w
      · simp only [ite_eq_right hp, finiteMean_zero]
    _ = _ := finiteMean_equiv (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) (Fin N))
      (fun p => if AnchorWitness G θ p.1 p.2 then
        (((anchorRootSet G θ p.1 i).card : ℝ) / N - w) ^ 2 else 0)

end SingletonTransfer.Structure.AnchorWitnessSampling
