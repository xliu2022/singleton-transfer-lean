module

public import SingletonTransfer.Regularity.HostRankTwoApproximation
public import SingletonTransfer.Regularity.ParentDecodedSourceEdits
public import SingletonTransfer.Regularity.RetainedPairEditBudget

/-!
# Actual host decoding with the pair alphabet chosen before final errors

The source is one colouring of the original unordered vertex sets. Retained
child-crossing pairs, including parent-colliding pairs, are compared with
that same source. The pair alphabet is selected from a fixed edit budget before the
arbitrary final regularity, balance, and test schedules. Retained-volume
normalization pays the old edits and new decoder edits within that budget;
the actual parent-collision contribution is displayed separately.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement

universe v

attribute [local instance] Classical.propDecidable

local instance hostRankTwoDecodedIndexDecEq (I : Type*) : DecidableEq I := Classical.decEq I

local instance hostRankTwoDecodedFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _

local instance hostRankTwoDecodedSigmaDecEq {I : Type*} {V : I → Type*} :
    DecidableEq (Sigma V) := Classical.decEq _

/-- The new pair alphabet and its divisibility are fixed before arbitrary
final error schedules. For every actual host colouring, the constructed
hierarchy captures the initial unary labels, is regular and equitable with
all full profiles realized, and decodes the actual retained host with the
prescribed edit budget plus the explicit parent-collision term. -/
theorem exists_host_rankTwo_decoding_before_errors
    (m c M₀ D₀ : ℕ) (a : ℕ → ℕ) (hm : 0 < m) (hc : 0 < c) (hD₀ : 0 < D₀)
    {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D₀ ∣ M ∧
      ∀ (η σ : ℕ → ℝ) (q : ℕ → ℕ),
        (∀ t, 0 < η t) → (∀ t, 0 < σ t ∧ σ t < 1) → (∀ t, 0 < q t) →
        ∃ U : ℕ, 0 < U ∧ ∀ D : ℕ, 0 < D →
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
                        ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P)) := by
  obtain ⟨M, hM, hM₀, hdivM, hbudgetM, _⟩ :=
    exists_colourPacking_parameters_divisible c M₀ D₀ hD₀
      (show 0 < ν / 2 by positivity)
  have hratio : (2 * c / M : ℝ) ≤ ν / 2 := by
    apply (div_le_iff₀ (Nat.cast_pos.mpr hM)).mpr
    simpa only [mul_comm (ν / 2)] using hbudgetM
  let ν₀ : ℝ := ν * (1 - ρ) ^ 2 / 2
  have hν₀ : 0 < ν₀ := by
    exact div_pos (mul_pos hν (sq_pos_of_pos (sub_pos.mpr hρ.2))) (by norm_num)
  refine ⟨M, hM, hM₀, hdivM, ?_⟩
  intro η σ q hη hσ hq
  obtain ⟨U, hU, hbound⟩ := exists_host_rankTwo_approximation_bound.{v}
    m c M a hc hM hρ.1 hν₀ η σ q hη hσ hq
  refine ⟨U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNspec⟩ := hbound D hD
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ H
  obtain ⟨b, h, C, P, Q, decode, g, hC, hh, hdiv, hcount, hsurj, hinj,
      hvolume, hdiscard, hcapture, hreg, heq, happ, hbalance, hfull, hne,
      hfg, hdecode, _htotal⟩ := hNspec n hn V hsize P₀ (hostFaceSource H)
  let : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
  have holdvolume : Fintype.card (Sigma V) = m * n := by
    simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have holdpos : 0 < Fintype.card (Sigma V) := by
    rw [holdvolume]
    exact Nat.mul_pos hm (hN.trans_le hn)
  have hretained : (1 - ρ) * (Fintype.card (Sigma V) : ℝ) ≤
      Fintype.card (Sigma (VertexClass P)) := by
    have heq' : (Fintype.card (Sigma (VertexClass P)) : ℝ) +
        (∑ i, (P i).exceptional.card : ℕ) = Fintype.card (Sigma V) := by
      exact_mod_cast hvolume
    linarith
  have hretpos : 0 < Fintype.card (Sigma (VertexClass P)) := by
    exact Nat.cast_pos.mp ((mul_pos (sub_pos.mpr hρ.2)
      (Nat.cast_pos.mpr holdpos)).trans_le hretained)
  have hnewvolume : (Fintype.card (Sigma (VertexClass P)) : ℝ) =
      (Fintype.card (Index P) : ℝ) * h := by
    simp only [Fintype.card_sigma, ParentBlocks.card_vertexClass,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Nat.cast_mul, Nat.cast_id]
  have holdvolume' : (Fintype.card (Sigma V) : ℝ) =
      (Fintype.card (Fin m) : ℝ) * n := by
    rw [holdvolume, Nat.cast_mul, Fintype.card_fin]
  have hnormalized := normalized_pair_decoded_parentSource_le
    (parent P) (coordinateEmbedding P) hinj n h hsize (ParentBlocks.card_vertexClass P)
    hretpos (hostFaceSource H) g (⟨0, hc⟩ : Fin c)
    (hostFaceSource (fun E => H (E.image (vertexMap (parent P) (coordinateEmbedding P)))))
    (by
      intro e he x
      convert hostFaceSource_parentEmbedding (k := 2) H (parent P)
        (coordinateEmbedding P) e he x using 1
      unfold hostFaceSource
      apply congrArg H
      ext y
      simp only [Finset.mem_image])
    (Q.topLabel) decode hν₀.le (by positivity : (0 : ℝ) ≤ 2 * c / M) hfg hdecode
  rw [← hnewvolume, ← holdvolume'] at hnormalized
  have hfinal :
      ν₀ * ((Fintype.card (Sigma V) : ℝ) /
        Fintype.card (Sigma (VertexClass P))) ^ 2 +
        (n : ℝ) / Fintype.card (Sigma (VertexClass P)) + (2 * c / M : ℝ) ≤
          ν + (n : ℝ) / Fintype.card (Sigma (VertexClass P)) := by
    exact retained_pair_edit_budget holdpos hvolume hρ.2 hdiscard hν.le hratio
  exact ⟨b, h, C, P, Q, decode, hC, hh, hdiv, hcount, hsurj, hinj, hvolume,
    hdiscard, hretpos, hcapture, hreg, heq, happ, hbalance, hfull, hne,
    hnormalized.trans hfinal⟩

end SingletonTransfer.Regularity.ComplexPartition
