module

public import SingletonTransfer.Regularity.RankTwoHostConstructionBounds

/-! Actual retained-host decoding preserves the displayed forward bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition
open scoped BigOperators
open PartiteComplex ParentBlocks FacePartition VertexRefinement
universe v
attribute [local instance] Classical.propDecidable
local instance rankTwoDecodedBoundIndexDecEq (I : Type*) : DecidableEq I := Classical.decEq I
local instance rankTwoDecodedBoundFinDecEq (n : ℕ) : DecidableEq (Fin n) := Classical.decEq _
local instance rankTwoDecodedBoundSigmaDecEq {I : Type*} {V : I → Type*} : DecidableEq (Sigma V) := Classical.decEq _

theorem rankTwoDecodedBound_of_approximation (m c M : ℕ) (a : ℕ → ℕ)
    (hm : 0 < m) (hc : 0 < c) {ρ ν : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν)
    (η σ : ℕ → ℝ) (q : ℕ → ℕ) (U : ℕ)
    (hratio : (2*c/M : ℝ) ≤ ν/2)
    (happrox : RankTwoApproximationBound.{v} m c M a hc ρ (ν*(1-ρ)^2/2) η σ q U) :
    RankTwoDecodedBound.{v} m c M a ρ ν η σ q U := by
  let ν₀ : ℝ := ν*(1-ρ)^2/2
  have hν₀ : 0 < ν₀ := div_pos (mul_pos hν (sq_pos_of_pos (sub_pos.mpr hρ.2))) (by norm_num)
  intro D hD
  obtain ⟨N, hN, hNspec⟩ := happrox D hD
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
    (Q.topLabel) decode hν₀.le (by positivity : (0 : ℝ) ≤ 2 * c / M) hfg (by
      intro e
      convert hdecode e using 1
      apply congrArg (fun E : Finset (LocalVertices (VertexClass P) e.val) => (E.card : ℝ))
      ext x
      simp only [mem_changedLabels, parentColourPullback]
      rfl)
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
