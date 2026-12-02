module

public import SingletonTransfer.Regularity.RationalHostRankTwoApproximation
public import SingletonTransfer.Regularity.RankTwoDecodedBound
public import SingletonTransfer.Regularity.RankTwoFullDomainBound

/-! The executable pair-host bound gives the actual original-domain
recolouring, with every subsequent host-order threshold still unrestricted. -/

@[expose] public section

namespace SingletonTransfer.Regularity.ComplexPartition
universe v

def rationalRankTwoFullDomainBound (m c M : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (η σ : ℕ → ℚ) (q : ℕ → ℕ) : ℕ :=
  rationalRankTwoApproximationBound m c M a ρ (ν*(1-ρ)^2/2) η σ q

theorem rationalRankTwoFullDomainBound_pos (m c M : ℕ) (a : ℕ → ℕ) (ρ ν : ℚ)
    (η σ : ℕ → ℚ) (q : ℕ → ℕ) : 0 < rationalRankTwoFullDomainBound m c M a ρ ν η σ q :=
  rationalRankTwoApproximationBound_pos _ _ _ _ _ _ _ _ _

noncomputable section
attribute [local instance] Classical.propDecidable

/-- A fixed rational alphabet satisfying the displayed decoding budget
supports all rational test/error schedules at the computable bound. -/
theorem rational_rankTwo_fullDomain_bound
    (m c M : ℕ) (a : ℕ → ℕ) (hm : 0 < m) (hc : 0 < c) (hM : 0 < M)
    {ρ ν : ℚ} (hρ : 0 < ρ ∧ ρ < 1) (hν : 0 < ν)
    (η σ : ℕ → ℚ) (q : ℕ → ℕ)
    (hη : ∀ t, 0 < η t) (hσ : ∀ t, 0 < σ t ∧ σ t < 1)
    (hq : ∀ t, 0 < q t) (hratio : 2*(c : ℚ)/M ≤ ν/2) :
    RankTwoFullDomainBound.{v} m c M a (ρ : ℝ) (ν : ℝ)
      (fun t => (η t : ℝ)) (fun t => (σ t : ℝ)) q
      (rationalRankTwoFullDomainBound m c M a ρ ν η σ q) := by
  let ν₀ : ℚ := ν*(1-ρ)^2/2
  have hν₀ : 0 < ν₀ :=
    div_pos (mul_pos hν (sq_pos_of_pos (sub_pos.mpr hρ.2))) (by norm_num)
  have happrox : RankTwoApproximationBound.{v} m c M a hc (ρ : ℝ) (ν₀ : ℝ)
      (fun t => (η t : ℝ)) (fun t => (σ t : ℝ)) q
      (rationalRankTwoFullDomainBound m c M a ρ ν η σ q) :=
    rational_host_rankTwo_approximation_bound m c M a hc hM hρ.1 hν₀ η σ q hη hσ hq
  have hνcast : (ν₀ : ℝ) = (ν : ℝ)*(1-(ρ : ℝ))^2/2 := by
    simp only [ν₀, Rat.cast_mul, Rat.cast_div, Rat.cast_sub, Rat.cast_one,
      Rat.cast_ofNat, Rat.cast_pow]
  rw [hνcast] at happrox
  have hratioR : (2*c/M : ℝ) ≤ (ν : ℝ)/2 := by
    have h : ((2*(c : ℚ)/M : ℚ) : ℝ) ≤ ((ν/2 : ℚ) : ℝ) := Rat.cast_le.mpr hratio
    simpa only [Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h
  have hρR : (0 : ℝ) < (ρ : ℝ) ∧ (ρ : ℝ) < 1 :=
    ⟨Rat.cast_pos.mpr hρ.1, by exact_mod_cast hρ.2⟩
  exact rankTwoFullDomainBound_of_decoded m c M a hm (Rat.cast_pos.mpr hν) _ _ q _
    (rankTwoDecodedBound_of_approximation m c M a hm hc hρR (Rat.cast_pos.mpr hν)
      _ _ q _ hratioR happrox)

end
end SingletonTransfer.Regularity.ComplexPartition
