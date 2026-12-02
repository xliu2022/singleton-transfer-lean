module

public import SingletonTransfer.Regularity.RationalHierarchyOneParameters
public import SingletonTransfer.Regularity.RationalRankTwoFullDomain
public import SingletonTransfer.Regularity.HierarchyOneOfFullDomain

/-! An executable forward complexity for the genuine rank-one host
hierarchy construction, before terminal order and divisibility requests. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity
open ComplexPartition
universe u
attribute [local instance] Classical.propDecidable

/-- Rational schedules give a displayed computable host-hierarchy complexity.
Only the later lower bound on host order is existential. -/
theorem rationalHostHierarchyOneBound_spec
    (c m t₀ : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hm : 0 < m)
    {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ a t, 0 < q a t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ) (hδ : ∀ a t j, 0 < δ a t j)
    (σ : (ℕ → ℕ) → ℕ → ℚ) (hσ : ∀ a t, 0 < σ a t ∧ σ a t < 1) :
    HostHierarchyConstructionBound.{u} 1 c m t₀ a (ν : ℝ) (ρ : ℝ) q
      (fun a t j => (δ a t j : ℝ)) (fun a t => (σ a t : ℝ))
      (rationalHostHierarchyOneBound c m t₀ a ν ρ q δ σ) := by
  let s := rationalBaseSubdivision t₀ ν
  let ρ₀ := rationalBaseDiscard ρ
  let M := rationalPairAlphabet c (ν/2)
  let b := rankTwoAlphabet M
  let η := fun t => δ b t 2
  let U := rationalRankTwoFullDomainBound (m*s) c M a ρ₀ (ν/2) η (σ b) (q b)
  have hs : 0 < s := rationalBaseSubdivision_pos t₀ ν
  have hρ₀ : 0 < ρ₀ := rationalBaseDiscard_pos hρ
  have hρ₀one : ρ₀ < 1 := rationalBaseDiscard_lt_one ρ
  have hM : 0 < M := rationalPairAlphabet_pos c (ν/2)
  have hνhalf : 0 < ν/2 := div_pos hν (by norm_num)
  have hfull := rational_rankTwo_fullDomain_bound.{u} (m*s) c M a (Nat.mul_pos hm hs)
    hc hM ⟨hρ₀,hρ₀one⟩ hνhalf η (σ b) (q b)
    (fun t => hδ b t 2) (hσ b) (hq b) (rationalPairAlphabet_ratio c hνhalf)
  have hcast : ((ν/2 : ℚ) : ℝ) = (ν : ℝ)/2 := by
    simp only [Rat.cast_div, Rat.cast_ofNat]
  rw [hcast] at hfull
  have hreciprocal : (1 : ℝ)/(m*s : ℕ) ≤ (ν : ℝ)/2 := by
    have h : ((1/(m*s : ℕ) : ℚ) : ℝ) ≤ ((ν/2 : ℚ) : ℝ) :=
      Rat.cast_le.mpr (rationalBaseSubdivision_reciprocal hm t₀ hν)
    simpa only [Rat.cast_div, Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat] using h
  have hdiscard : (ρ₀ : ℝ)+(ρ₀ : ℝ) ≤ (ρ : ℝ) := by
    have h : ((ρ₀+ρ₀ : ℚ) : ℝ) ≤ (ρ : ℝ) := Rat.cast_le.mpr (rationalBaseDiscard_total ρ)
    simpa only [Rat.cast_add] using h
  change HostHierarchyConstructionBound.{u} 1 c m t₀ a (ν : ℝ) (ρ : ℝ) q
    (fun a t j => (δ a t j : ℝ)) (fun a t => (σ a t : ℝ)) (max U (max 1 M))
  exact hostHierarchyOneBound_of_fullDomain c m t₀ s M U a hm hs hM
    (Rat.cast_pos.mpr hρ₀) hdiscard (rationalBaseSubdivision_floor hm t₀ ν)
    hreciprocal q (fun a t j => (δ a t j : ℝ)) (fun a t => (σ a t : ℝ)) hfull

end SingletonTransfer.Regularity
