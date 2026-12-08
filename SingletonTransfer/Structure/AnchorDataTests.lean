module

public import SingletonTransfer.Structure.AnchorAverages
public import SingletonTransfer.Structure.AnchorLabelMoments

/-!
# The data-copy loss is an exact finite local test

All vertices of a forbidden homomorphic image, including isolated vertices,
are sampled independently.  The test requires their actual anchor labels to
be data and tests exactly their original edges.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon SamplingProbability
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

universe u
variable {r q N : ℕ} {U : Type u} [Fintype U] [DecidableEq U]

/-- Adjoin isolated anchor/witness labels while retaining every tested data vertex. -/
def freshGraph (Q : KGraph (r + 3) U) : KGraph (r + 3) (FreshVertex q U) where
  edges := Q.edges.image (fun e => e.image Sum.inr)
  uniform := by
    intro e he
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.card_image_of_injective _ Sum.inr_injective]
    exact Q.uniform s hs

def freshEdge (Q : KGraph (r + 3) U) (e : Q.edges) : (freshGraph (q := q) Q).edges :=
  ⟨e.val.image Sum.inr, Finset.mem_image.mpr ⟨e.val, e.property, rfl⟩⟩

def dataTest (Q : KGraph (r + 3) U)
    (bits : (freshGraph (q := q) Q).edges ⊕ FreshPairIndex q U → Bool) : ℝ :=
  if freshWitness bits ∧ (∀ u, freshLabel bits u = none) ∧
    ∀ e : Q.edges, bits (Sum.inl (freshEdge Q e)) = true then 1 else 0

theorem dataTest_finite (Q : KGraph (r + 3) U) (G : KGraph (r + 3) (Fin N))
    (θ : ℝ) (f : FreshVertex q U → Fin N) :
    dataTest Q (finiteThresholdBits (freshGraph Q) (freshEndpoints q) G θ f) =
      if AnchorWitness G θ (fun j => f (Sum.inl (Sum.inl j)))
          (fun j => f (Sum.inl (Sum.inr j))) ∧
        (fun u => f (Sum.inr u)) ∈ dataHomFunctions Q G
          (anchorLabel G θ (fun j => f (Sum.inl (Sum.inl j)))) then 1 else 0 := by
  have he : (∀ e : Q.edges,
      finiteThresholdBits (freshGraph Q) (freshEndpoints q) G θ f
        (Sum.inl (freshEdge Q e)) = true) ↔
      ∀ e ∈ Q.edges, e.image (fun u => f (Sum.inr u)) ∈ G.edges := by
    constructor
    · intro h e he
      have ht := of_decide_eq_true (h ⟨e, he⟩)
      simpa only [freshEdge, Finset.image_image, Function.comp_def] using ht
    · intro h e
      apply decide_eq_true
      simpa only [freshEdge, Finset.image_image, Function.comp_def] using h e.val e.property
  unfold dataTest
  rw [freshWitness_finite]
  simp only [freshLabel_finite, he, mem_dataHomFunctions]
  congr 1
  apply propext
  tauto

theorem finiteMean_dataHomFunctions (Q : KGraph (r + 3) U) (G : KGraph (r + 3) (Fin N))
    (label : Fin N → Option (Fin q)) :
    finiteMean (fun f : U → Fin N => if f ∈ dataHomFunctions Q G label then (1 : ℝ) else 0) =
      dataHomMass Q G label := by
  simp only [finiteMean, Finset.sum_boole, dataHomMass,
    Fintype.card_fun, Fintype.card_fin, Nat.cast_pow]
  simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]

/-- No collision correction is needed for the homomorphism-count term. -/
theorem finiteLocalTest_data (Q : KGraph (r + 3) U) (G : KGraph (r + 3) (Fin N)) (θ : ℝ) :
    finiteLocalTest (freshGraph (q := q) Q) (freshEndpoints q) G θ (dataTest Q) =
      anchorWeightedLoss G θ (fun a : Fin q → Fin N => dataHomMass Q G (anchorLabel G θ a)) := by
  rw [finiteLocalTest_eq_mean, anchorWeightedLoss_eq_mean]
  simp only [dataTest_finite]
  rw [finiteMean_sumArrow (fun (p : Vertex q → Fin N) (f : U → Fin N) =>
    if AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) ∧
        f ∈ dataHomFunctions Q G (anchorLabel G θ (fun j => p (Sum.inl j))) then 1 else 0)]
  calc
    _ = finiteMean (fun p : Vertex q → Fin N =>
        if AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j)) then
          dataHomMass Q G (anchorLabel G θ (fun j => p (Sum.inl j))) else 0) := by
      congr 1
      funext p
      by_cases hp : AnchorWitness G θ (fun j => p (Sum.inl j)) (fun j => p (Sum.inr j))
      · simp only [hp, true_and, ite_true]
        exact finiteMean_dataHomFunctions Q G _
      · simp only [hp, false_and, ite_false, finiteMean_zero]
    _ = _ := finiteMean_equiv (Equiv.sumArrowEquivProdArrow (Fin q) (Fin q) (Fin N))
      (fun p => if AnchorWitness G θ p.1 p.2 then dataHomMass Q G (anchorLabel G θ p.1) else 0)

end SingletonTransfer.Structure.AnchorWitnessSampling
