module

public import SingletonTransfer.Regularity.RankTwoHostConstructionBounds

/-! The actual original-domain extension retains the same displayed complexity. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition
open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement
universe v
attribute [local instance] Classical.propDecidable
local instance rankTwoFullDomainBoundIndexDecEq (I : Type*) : DecidableEq I := Classical.decEq I
local instance rankTwoFullDomainBoundFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance rankTwoFullDomainBoundSigmaDecEq {I : Type*} {V : I → Type*} : DecidableEq (Sigma V) := Classical.decEq _

theorem rankTwoFullDomainBound_of_decoded (m c M : ℕ) (a : ℕ → ℕ)
    (hm : 0 < m) {ρ ν : ℝ} (hν : 0 < ν)
    (η σ : ℕ → ℝ) (q : ℕ → ℕ) (U : ℕ)
    (hdecoded : RankTwoDecodedBound.{v} m c M a ρ ν η σ q U) :
    RankTwoFullDomainBound.{v} m c M a ρ ν η σ q U := by
  intro D hD
  obtain ⟨N, hN, hNconstruct⟩ := hdecoded D hD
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
