module

public import SingletonTransfer.Regularity.RawPairHostSource
public import SingletonTransfer.Regularity.HostRankTwoFullDomain

/-!
# Constructing the next pair hierarchy from actual raw face labels

An arbitrary bounded raw triple face partition supplies its actual pair
labels as a whole-host finite-colour source. The host construction then
produces equal child classes, a regular equitable balanced pair hierarchy,
and a genuine full-host approximation of those old labels. All numerical
bounds precede the actual host and raw partition; the new alphabet also
precedes arbitrary requested final error and test schedules.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement

universe v

attribute [local instance] Classical.propDecidable

local instance rawPairRepairIndexDecEq (I : Type*) : DecidableEq I := Classical.decEq I
local instance rawPairRepairFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance rawPairRepairSigmaDecEq {I : Type*} {V : I → Type*} :
    DecidableEq (Sigma V) := Classical.decEq _

/-- Repair the actual labels of a raw pair partition, retaining an
arbitrary initial unary hierarchy. The same child geometry supports Q,
its decoder, and the total repaired old-label source. The final error is
a count of true source disagreements on original unordered vertex sets. -/
theorem exists_raw_pair_hierarchy_repair_before_errors
    (m T M₀ D₀ : ℕ) (a : ℕ → ℕ) (hm : 0 < m) (hT : 0 < T) (hD₀ : 0 < D₀)
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D₀ ∣ M ∧
      ∀ (η σ : ℕ → ℝ) (q : ℕ → ℕ),
        (∀ t, 0 < η t) → (∀ t, 0 < σ t ∧ σ t < 1) → (∀ t, 0 < q t) →
        ∃ U : ℕ, 0 < U ∧ ∀ D : ℕ, 0 < D →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (V : Fin m → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a) (A : FacePartition 3 (Fin m) V)
                (hA : ∀ X, A.size X ≤ T),
                ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V 1 b)
                  (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
                  letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
                  ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                    (decode : ∀ _e : Face 2 (Index P), Fin M → Fin T)
                    (L' : Finset (Sigma V) → Fin T),
                    C.Refines P₀ ∧ 0 < h ∧ D ∣ h ∧
                    (∀ j, Fintype.card (VertexClass P j) = h) ∧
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
                        (hostFaceSource (fun E => A.rawPairHostSource hA hT (E.image
                          (vertexMap (parent P) (coordinateEmbedding P)))))
                        (fun e => decode e ∘ Q.topLabel e) : ℝ) /
                      (Fintype.card (Sigma (VertexClass P)) : ℝ) ^ 2 ≤
                        ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ e x, L' ((LocalVertices.toEdge x).image
                      (vertexMap (parent P) (coordinateEmbedding P))) =
                        decode e (Q.topLabel e x)) ∧
                    (∀ E, (¬ ∃ (e : Face 2 (Index P))
                      (x : LocalVertices (VertexClass P) e.val),
                      (LocalVertices.toEdge x).image
                        (vertexMap (parent P) (coordinateEmbedding P)) = E) → L' E = A.rawPairHostSource hA hT E) ∧
                    2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
                      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (m : ℝ) := by
  obtain ⟨M, hM, hM₀, hdivM, hconstruct⟩ :=
    exists_host_rankTwo_full_domain_before_errors.{v}
      m T M₀ D₀ a hm hT hD₀ hρ hν
  refine ⟨M, hM, hM₀, hdivM, ?_⟩
  intro η σ q hη hσ hq
  obtain ⟨U, hU, hUconstruct⟩ := hconstruct η σ q hη hσ hq
  refine ⟨U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hUconstruct D hD
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ A hA
  obtain ⟨b, h, C, P, Q, decode, L', hC, hh, hdiv, hcount, hsurj, hinj,
      hvolume, hdiscard, hretpos, hcapture, hreg, heq, happ, hbalance,
      hfull, hne, herror, hdecode, houtside, htotal⟩ :=
    hNconstruct n hn V hsize P₀ (A.rawPairHostSource hA hT)
  exact ⟨b, h, C, P, Q, decode, L', hC, hh, hdiv, ParentBlocks.card_vertexClass P,
    hcount, hsurj, hinj, hvolume, hdiscard, hretpos, hcapture, hreg, heq, happ,
    hbalance, hfull, hne, herror, hdecode, houtside, htotal⟩

end SingletonTransfer.Regularity.ComplexPartition
