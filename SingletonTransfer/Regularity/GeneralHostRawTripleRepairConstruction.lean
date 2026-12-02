module

public import SingletonTransfer.Regularity.GeneralRawPairHierarchyRepair
public import SingletonTransfer.Regularity.HostRawTripleRepairStep

/-!
# Uniform actual geometric triple repair for arbitrary finite parent types

The numerical cutoffs precede the actual parent type. One actual new
regular equitable balanced pair hierarchy repairs the raw labels, and
that same construction supplies fixed-original-host energy control and
valid numerical Steps for every original embedding and unchanged source.
No reindexing of the original raw partition or of the output hierarchy
is required by the caller.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement WeightedKernel

universe u v w z

attribute [local instance] Classical.propDecidable

local instance generalRawTripleConstructionIndexDecEq (I : Type*) : DecidableEq I :=
  Classical.decEq I
local instance generalRawTripleConstructionFinDecEq (n : ℕ) : DecidableEq (Fin n) :=
  Classical.decEq _
local instance generalRawTripleConstructionSigmaDecEq {I : Type*} {V : I → Type*} :
    DecidableEq (Sigma V) := Classical.decEq _

private theorem generalRawPairSource_decidableEq_irrel
    {I : Type*} [LinearOrder I] {V : I → Type*} {T : ℕ}
    (d₁ d₂ : DecidableEq (Sigma V)) (A : FacePartition 3 I V)
    (hA : ∀ X, A.size X ≤ T) (hT : 0 < T) :
    @rawPairHostSource I _ V T d₁ A hA hT = @rawPairHostSource I _ V T d₂ A hA hT := by
  have h : d₁ = d₂ := Subsingleton.elim _ _
  cases h
  rfl

/-- A genuine next pair hierarchy for an arbitrary finite parent type of
prescribed order. The original raw labels are approximated on the actual
original host, with exact initial unary capture and one common child geometry. -/
theorem exists_general_host_raw_triple_repair_before_errors
    (m T M₀ D₀ : ℕ) (a : ℕ → ℕ) (hm : 0 < m) (hT : 0 < T) (hD₀ : 0 < D₀)
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D₀ ∣ M ∧
      ∀ (η σ : ℕ → ℝ) (q : ℕ → ℕ),
        (∀ t, 0 < η t) → (∀ t, 0 < σ t ∧ σ t < 1) → (∀ t, 0 < q t) →
        ∃ U : ℕ, 0 < U ∧ ∀ D : ℕ, 0 < D →
          ∃ N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
            ∀ (I : Type u) [Fintype I] [LinearOrder I] (hI : Fintype.card I = m)
              (V : I → Type v) [∀ i, Fintype (V i)],
              (∀ i, Fintype.card (V i) = n) →
              ∀ (P₀ : Labeling V 1 a) (A : FacePartition 3 I V)
                (hA : ∀ X, A.size X ≤ T),
                let e := ordinalIndexEquiv hI
                let V₀ : Fin m → Type v := fun i => V (e i)
                ∃ (b : ℕ → ℕ) (h : ℕ) (C : Labeling V₀ 1 b)
                  (P : ∀ i, InitialVertexPartition ∅ (C.unaryColour i) h),
                  letI : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
                  let τ : Index P → I := fun j => e (parent P j)
                  ∃ (Q : Labeling (VertexClass P) 2 (rankTwoAlphabet M))
                    (decode : ∀ _e : Face 2 (Index P), Fin M → Fin T)
                    (L' : Finset (Sigma V) → Fin T)
                    (unary : Index P → Fin (a 1)),
                    C.Refines (P₀.unaryReindex e) ∧ 0 < h ∧ D ∣ h ∧
                    (∀ j, Fintype.card (VertexClass P j) = h) ∧
                    Fintype.card (Index P) ≤ U ∧ Function.Surjective τ ∧
                    Function.Injective (vertexMap τ (coordinateEmbedding P)) ∧
                    Fintype.card (Sigma (VertexClass P)) +
                      (∑ i, (P i).exceptional.card) = Fintype.card (Sigma V) ∧
                    ((∑ i, (P i).exceptional.card : ℕ) : ℝ) ≤
                      ρ * Fintype.card (Sigma V) ∧
                    0 < Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ j x, P₀.unaryColour (τ j) (coordinateEmbedding P j x) = unary j) ∧
                    (∀ d : Profile (Index P) 1 a,
                      (Q.truncate (by omega : 1 ≤ 2)).Refines
                        (P₀.parentPullback τ (coordinateEmbedding P) d)) ∧
                    RegularCells Q (fun _ => q (Fintype.card (Index P)))
                      (fun _ => η (Fintype.card (Index P))) ∧
                    EquitableCells Q ∧
                    ApproxEquitableCells Q (fun _ => η (Fintype.card (Index P))) ∧
                    BalancedProfiles Q (σ (Fintype.card (Index P))) ∧
                    (∀ p : Profile (Index P) 2 (rankTwoAlphabet M), (fiber Q p).Nonempty) ∧
                    (∀ e j, (labelCell (Q.topLabel e) j).Nonempty) ∧
                    2 * (colourEditCount
                        (hostFaceSource (fun E => A.rawPairHostSource hA hT (E.image
                          (vertexMap τ (coordinateEmbedding P)))))
                        (fun e => decode e ∘ Q.topLabel e) : ℝ) /
                      (Fintype.card (Sigma (VertexClass P)) : ℝ) ^ 2 ≤
                        ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P)) ∧
                    (∀ e x, L' ((LocalVertices.toEdge x).image
                      (vertexMap τ (coordinateEmbedding P))) =
                        decode e (Q.topLabel e x)) ∧
                    (∀ E, (¬ ∃ (e : Face 2 (Index P))
                      (x : LocalVertices (VertexClass P) e.val),
                      (LocalVertices.toEdge x).image
                        (vertexMap τ (coordinateEmbedding P)) = E) →
                        L' E = A.rawPairHostSource hA hT E) ∧
                    2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
                      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (m : ℝ) ∧
                    ∀ (Host : Type w) [Fintype Host] [DecidableEq Host]
                      (oldι : Sigma V ↪ Host) (Outside : Type z) [Fintype Outside]
                      (outside : Finset Host → Outside) (c : ℕ) (H : Finset Host → Fin c),
                      let newι := ((ParentBlocks.vertexEmbedding P).trans
                        (Equiv.sigmaCongrLeft e).toEmbedding).trans oldι
                      let raw := patchHostFacePartition oldι outside A.profile
                      (partitionColourEnergy (hostEdgeWeight 3) raw H ≤
                        partitionColourEnergy (hostEdgeWeight 3)
                          (patchHostHierarchyPartition (k := 3) newι raw Q) H +
                            6 * c * ν + 12 * c / (m : ℝ)) ∧
                      ∀ (aOld : ℕ → ℕ) (oldP : Labeling V 2 aOld),
                        A.CapturesHierarchy oldP →
                        FixedHostState.Step (hostEdgeWeight 3)
                          (FixedHostState.ofPartition
                            (patchHostHierarchyPartition (k := 3) oldι outside oldP) H)
                          (FixedHostState.ofPartition raw H)
                          (FixedHostState.ofPartition
                            (patchHostHierarchyPartition (k := 3) newι raw Q) H)
                          (6 * c * ν + 12 * c / (m : ℝ)) := by
  obtain ⟨M, hM, hM₀, hdivM, hconstruct⟩ :=
    exists_general_raw_pair_hierarchy_repair_before_errors.{u, v}
      m T M₀ D₀ a hm hT hD₀ hρ hν
  refine ⟨M, hM, hM₀, hdivM, ?_⟩
  intro η σ q hη hσ hq
  obtain ⟨U, hU, hUconstruct⟩ := hconstruct η σ q hη hσ hq
  refine ⟨U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hUconstruct D hD
  refine ⟨N, hN, ?_⟩
  intro n hn I instI instOrder hI V instV hsize P₀ A hA
  let e : Fin m ≃ I := ordinalIndexEquiv hI
  let V₀ : Fin m → Type v := fun i => V (e i)
  obtain ⟨b, h, C, P, Q, decode, L', unary, hC, hh, hdiv, hclass,
      hcount, hsurj, hinj, hvolume, hdiscard, hretpos, hunary, hcapture,
      hreg, heq, happ, hbalance, hfull, hne, herror, hdecode, houtside, htotal⟩ :=
    hNconstruct n hn I hI V hsize P₀ A hA
  let : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
  let τ : Index P → I := fun j => e (parent P j)
  refine ⟨b, h, C, P, Q, decode, L', unary, hC, hh, hdiv, hclass,
    hcount, hsurj, hinj, hvolume, hdiscard, hretpos, hunary, hcapture,
    hreg, heq, happ, hbalance, hfull, hne, herror, hdecode, houtside, htotal, ?_⟩
  intro Host instHost instHostDecEq oldι Outside instOutside outside c H newι raw
  have hnewι : (VertexRefinement.vertexEmbedding τ (coordinateEmbedding P) hinj).trans oldι =
      newι := rfl
  have hraw : patchHostFacePartition oldι outside A.profile = raw := rfl
  have hnpos : 0 < n := hN.trans_le hn
  have hIpos : 0 < Fintype.card I := by simpa only [hI] using hm
  have hpair : 2 * ((changedLabels (A.rawPairHostSource hA hT) L').card : ℝ) /
      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (Fintype.card I : ℝ) := by
    simpa only [hI] using htotal
  constructor
  · have he := A.partitionColourEnergy_host_raw_pair_repair_le (ν := ν) hA hT hnpos hIpos hsize
      τ (coordinateEmbedding P) hinj oldι outside Q decode L'
      (by
        intro D y
        convert hdecode D y using 1
        apply congrArg L'
        ext x
        simp only [Finset.mem_image]
        rfl)
      (by
        convert hpair using 1
        apply congrArg (fun f : Finset (Sigma V) → Fin T =>
          2 * ((changedLabels f L').card : ℝ) / (Fintype.card (Sigma V) : ℝ) ^ 2)
        exact generalRawPairSource_decidableEq_irrel _ _ A hA hT) H
    rw [hnewι, hraw] at he
    simpa only [hI, Fintype.card_fin] using he
  · intro aOld oldP hCapture
    let decode₃ := fun y : Σ e : Face 3 (Index P), Profile e.val 2 (rankTwoAlphabet M) =>
      A.parentRawProfileDecoder τ decode (raw ∅) y.1 y.2
    apply fixedHostState_step_of_pair_repair
      (patchHostHierarchyPartition (k := 3) oldι outside oldP) raw
      (patchHostHierarchyPartition (k := 3) newι raw Q) (Sum.elim id decode₃) H
    · exact patchHostHierarchyPartition_factors_of_captures oldι outside oldP A hCapture (by decide)
    · have hmass := A.parent_raw_profile_decoder_mass_le (ν := ν) hA hT hnpos hIpos hsize
        τ (coordinateEmbedding P) hinj oldι outside Q decode L'
        (by
          intro D y
          convert hdecode D y using 1
          apply congrArg L'
          ext x
          simp only [Finset.mem_image]
          rfl)
        (by
          convert hpair using 1
          apply congrArg (fun f : Finset (Sigma V) → Fin T =>
            2 * ((changedLabels f L').card : ℝ) / (Fintype.card (Sigma V) : ℝ) ^ 2)
          exact generalRawPairSource_decidableEq_irrel _ _ A hA hT)
      rw [hnewι, hraw] at hmass
      simpa only [hI] using hmass

end SingletonTransfer.Regularity.ComplexPartition
