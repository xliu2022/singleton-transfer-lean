module

public import SingletonTransfer.Regularity.HostRankTwoDecodedApproximation
public import SingletonTransfer.Regularity.HostSourceExtension
public import SingletonTransfer.Regularity.RetainedRankEditBudget

/-!
# Actual rank-two decoding on the full original host domain

The same constructed hierarchy and decoder extend to an actual colouring
of the original unordered vertex sets. Off retained child-crossing pairs,
the original host is preserved exactly. The global edit bound uses the
original host order and improves the collision term from n/R to 1/m.
This does not claim regularity on the preserved exceptional sets.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement

universe v

attribute [local instance] Classical.propDecidable

local instance hostFullDomainIndexDecEq (I : Type*) : DecidableEq I := Classical.decEq I
local instance hostFullDomainFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance hostFullDomainSigmaDecEq {I : Type*} {V : I → Type*} :
    DecidableEq (Sigma V) := Classical.decEq _

/-- The actual pair construction also supplies a full original-domain
recolouring with edit fraction at most nu + 1/m, using the same Q and decoder.
The pair alphabet still precedes arbitrary final error and test schedules. -/
theorem exists_host_rankTwo_full_domain_before_errors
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
                      (Fintype.card (Sigma V) : ℝ) ^ 2 ≤ ν + 1 / (m : ℝ) := by
  obtain ⟨M, hM, hM₀, hdivM, hconstruct⟩ :=
    exists_host_rankTwo_decoding_before_errors.{v} m c M₀ D₀ a hm hc hD₀ hρ hν
  refine ⟨M, hM, hM₀, hdivM, ?_⟩
  intro η σ q hη hσ hq
  obtain ⟨U, hU, hUconstruct⟩ := hconstruct η σ q hη hσ hq
  refine ⟨U, hU, ?_⟩
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hUconstruct D hD
  refine ⟨N, hN, ?_⟩
  intro n hn V instV hsize P₀ H
  obtain ⟨b, h, C, P, Q, decode, hC, hh, hdiv, hcount, hsurj, hinj,
      hvolume, hdiscard, hretpos, hcapture, hreg, heq, happ, hbalance,
      hfull, hne, herror⟩ := hNconstruct n hn V hsize P₀ H
  let : LinearOrder (Index P) := finiteIndexLinearOrder (Index P)
  let ι : Sigma (VertexClass P) ↪ Sigma V :=
    ⟨vertexMap (parent P) (coordinateEmbedding P), hinj⟩
  let H' := liftFaceSource H ι (fun e => decode e ∘ Q.topLabel e)
  refine ⟨b, h, C, P, Q, decode, H', hC, hh, hdiv, hcount, hsurj, hinj,
    hvolume, hdiscard, hretpos, hcapture, hreg, heq, happ, hbalance,
    hfull, hne, herror, ?_, ?_, ?_⟩
  · intro e x
    exact liftFaceSource_apply H ι (fun e => decode e ∘ Q.topLabel e) e x
  · intro E hE
    apply liftFaceSource_eq_of_no_assignment H ι _ E
    rintro ⟨⟨e, x⟩, hx⟩
    exact hE ⟨e, x, hx⟩
  · have hRN : Fintype.card (Sigma (VertexClass P)) ≤ Fintype.card (Sigma V) :=
      Fintype.card_le_of_injective ι ι.injective
    have hcount' : (changedLabels H H').card =
        colourEditCount (hostFaceSource (fun E => H (E.image
          (vertexMap (parent P) (coordinateEmbedding P)))))
          (fun e => decode e ∘ Q.topLabel e) := by
      exact card_changedLabels_liftFaceSource H ι _
    have he := original_pair_edit_budget (E := (changedLabels H H').card)
      hretpos hRN hν.le (by rw [hcount']; exact herror)
    have htotal : Fintype.card (Sigma V) = m * n := by
      simp only [Fintype.card_sigma, hsize, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
    have hn0 : (n : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr (hN.trans_le hn))
    have hm0 : (m : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.mpr hm)
    have hratio : (n : ℝ) / Fintype.card (Sigma V) = 1 / (m : ℝ) := by
      rw [htotal, Nat.cast_mul]
      field_simp
    simpa only [hratio] using he

end SingletonTransfer.Regularity.ComplexPartition
