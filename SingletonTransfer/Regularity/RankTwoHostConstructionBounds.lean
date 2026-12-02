module

public import SingletonTransfer.Regularity.HostRankTwoFullDomain

/-! Fixed-complexity contracts for the three actual pair-host constructions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition
open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement
universe v
attribute [local instance] Classical.propDecidable
local instance rankTwoHostConstructionBoundsIndexDecEq (I : Type*) : DecidableEq I := Classical.decEq I
local instance rankTwoHostConstructionBoundsFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance rankTwoHostConstructionBoundsSigmaDecEq {I : Type*} {V : I → Type*} : DecidableEq (Sigma V) := Classical.decEq _

def RankTwoApproximationBound (m c M : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (ρ ν : ℝ)
    (η σ : ℕ → ℝ) (q : ℕ → ℕ) (U : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D →
      ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
        ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
          (∀ i, Fintype.card (V i) = n) →
          ∀ (P₀ : Labeling V 1 a)
            (f : ∀ e : Face 2 (Fin m), LocalVertices V e.val → Fin c),
            ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V 1 b)
              (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
              letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
              ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                (decode : ∀ _e : Face 2 (Index P), Fin M → Fin c)
                (g : ∀ e : Face 2 (Fin m), LocalVertices V e.val → Fin c),
                C.Refines P₀ ∧ 0 < h ∧ D ∣ h ∧
                Fintype.card (Index P) ≤ U ∧ Function.Surjective (parent P) ∧
                Function.Injective (VertexRefinement.vertexMap
                  (parent P) (coordinateEmbedding P)) ∧
                Fintype.card (Sigma (VertexClass P)) +
                  (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                  ρ * Fintype.card (Sigma V) ∧
                (∀ d : Profile (Index P) 1 a,
                  (Q.truncate (by omega : 1 ≤ 2)).Refines
                    (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
                RegularCells Q (fun _ => q (Fintype.card (Index P)))
                  (fun _ => η (Fintype.card (Index P))) ∧
                EquitableCells Q ∧
                ApproxEquitableCells Q (fun _ => η (Fintype.card (Index P))) ∧
                BalancedProfiles Q (σ (Fintype.card (Index P))) ∧
                (∀ p : Profile (Index P) 2 (rankTwoAlphabet M), (fiber Q p).Nonempty) ∧
                (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                (∀ e, ((changedLabels (f e) (g e)).card : ℝ) ≤ ν * (n : ℝ) ^ 2) ∧
                (∀ e, ((changedLabels
                    (parentColourPullback (parent P) (coordinateEmbedding P) g ⟨0, hc⟩ e)
                    (decode e ∘ Q.topLabel e)).card : ℝ) ≤
                  (2 * c / M : ℝ) * (h : ℝ) ^ 2) ∧
                (colourEditCount
                    (parentColourPullback (parent P) (coordinateEmbedding P) f ⟨0, hc⟩)
                    (fun e => decode e ∘ Q.topLabel e) : ℝ) ≤
                  (Fintype.card (Face 2 (Fin m)) : ℝ) * (ν * (n : ℝ) ^ 2) +
                  (Fintype.card (Face 2 (Index P)) : ℝ) *
                    ((2 * c / M : ℝ) * (h : ℝ) ^ 2)

def RankTwoDecodedBound (m c M : ℕ) (a : ℕ → ℕ) (ρ ν : ℝ)
    (η σ : ℕ → ℝ) (q : ℕ → ℕ) (U : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
                ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V 1 b)
                  (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
                  letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
                  ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                    (decode : ∀ _e : Face 2 (Index P), Fin M → Fin c),
                    C.Refines P₀ ∧ 0 < h ∧ D ∣ h ∧
                    Fintype.card (Index P) ≤ U ∧ Function.Surjective (parent P) ∧
                    Function.Injective (vertexMap (parent P) (coordinateEmbedding P)) ∧
                    Fintype.card (Sigma (VertexClass P)) +
                      (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                    ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                      ρ * Fintype.card (Sigma V) ∧
                    0 < Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ d : Profile (Index P) 1 a,
                      (Q.truncate (by omega : 1 ≤ 2)).Refines
                        (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
                    RegularCells Q (fun _ => q (Fintype.card (Index P)))
                      (fun _ => η (Fintype.card (Index P))) ∧
                    EquitableCells Q ∧
                    ApproxEquitableCells Q (fun _ => η (Fintype.card (Index P))) ∧
                    BalancedProfiles Q (σ (Fintype.card (Index P))) ∧
                    (∀ p : Profile (Index P) 2 (rankTwoAlphabet M), (fiber Q p).Nonempty) ∧
                    (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                    2 * (colourEditCount
                        (hostFaceSource (fun E => H (E.image
                          (vertexMap (parent P) (coordinateEmbedding P)))))
                        (fun e => decode e ∘ Q.topLabel e) : ℝ) /
                      (Fintype.card (Sigma (VertexClass P)) : ℝ) ^ 2 ≤
                        ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P))

def RankTwoFullDomainBound (m c M : ℕ) (a : ℕ → ℕ) (ρ ν : ℝ)
    (η σ : ℕ → ℝ) (q : ℕ → ℕ) (U : ℕ) : Prop :=
  ∀ D : ℕ, 0 < D →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a) (H : Finset (Sigma V) → Fin c),
                ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V 1 b)
                  (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
                  letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
                  ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                    (decode : ∀ _e : Face 2 (Index P), Fin M → Fin c)
                    (H' : Finset (Sigma V) → Fin c),
                    C.Refines P₀ ∧ 0 < h ∧ D ∣ h ∧
                    Fintype.card (Index P) ≤ U ∧ Function.Surjective (parent P) ∧
                    Function.Injective (vertexMap (parent P) (coordinateEmbedding P)) ∧
                    Fintype.card (Sigma (VertexClass P)) +
                      (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                    ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                      ρ * Fintype.card (Sigma V) ∧
                    0 < Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ d : Profile (Index P) 1 a,
                      (Q.truncate (by omega : 1 ≤ 2)).Refines
                        (P₀.parentPullback (parent P) (coordinateEmbedding P) d)) ∧
                    RegularCells Q (fun _ => q (Fintype.card (Index P)))
                      (fun _ => η (Fintype.card (Index P))) ∧
                    EquitableCells Q ∧
                    ApproxEquitableCells Q (fun _ => η (Fintype.card (Index P))) ∧
                    BalancedProfiles Q (σ (Fintype.card (Index P))) ∧
                    (∀ p : Profile (Index P) 2 (rankTwoAlphabet M), (fiber Q p).Nonempty) ∧
                    (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                    2 * (colourEditCount
                        (hostFaceSource (fun E => H (E.image
                          (vertexMap (parent P) (coordinateEmbedding P)))))
                        (fun e => decode e ∘ Q.topLabel e) : ℝ) /
                      (Fintype.card (Sigma (VertexClass P)) : ℝ) ^ 2 ≤
                        ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ e x, H' ((LocalVertices.toEdge x).image
                      (vertexMap (parent P) (coordinateEmbedding P))) =
                        decode e (Q.topLabel e x)) ∧
                    (∀ E, (¬ ∃ (e : Face 2 (Index P))
                      (x : LocalVertices (VertexClass P) e.val),
                      (LocalVertices.toEdge x).image
                        (vertexMap (parent P) (coordinateEmbedding P)) = E) → H' E = H E) ∧
                    2 * ((changedLabels H H').card : ℝ) /
                      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (m : ℝ)

end SingletonTransfer.Regularity.ComplexPartition
