module

public import SingletonTransfer.Regularity.RationalHostHierarchyOne
public import SingletonTransfer.Regularity.RationalHostSourceStabilization

/-! A complete executable forward bound for the original-host rank-one
source stabilization. Every iteration uses the actual displayed host
constructor; only the later minimum host order remains existential. -/

@[expose] public section

namespace SingletonTransfer.Regularity.RankHostGeometry

open ComplexPartition

universe u

def rationalRankOneInitialBound (c m t₀ : ℕ) (a : ℕ → ℕ)
    (ν ρ : ℚ) (q : (ℕ → ℕ) → ℕ → ℕ)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ) : ℕ :=
  rationalHostHierarchyOneBound 1 m (rationalSourceClassFloor 1 c m t₀ ν) a
    1 (rationalSourceInitialDiscard ρ) q δ (fun _ _ => 1/2)

def rationalRankOneRepairBound (c : ℕ) (ν ρ : ℚ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ)
    (γ : (ℕ → ℕ) → ℕ → ℚ) (z : Fin 3 → ℕ) : ℕ :=
  rationalHostHierarchyOneBound (rationalSourceRawBound 1 c q γ z)
    (max 1 (z 0)) (max 1 (z 0)) (fun _ => 1)
    (rationalRankRepairTolerance 3 c ν) (rationalRankDiscardTolerance 3 c ν ρ)
    q δ (fun _ _ => 1/2)

def rationalRankOneSourceBound (c m t₀ : ℕ) (a : ℕ → ℕ) (ν ρ : ℚ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ)
    (γ : (ℕ → ℕ) → ℕ → ℚ) : ℕ :=
  rationalSourceStabilizationComplexity 1 c q γ ν
    (rationalRankOneRepairBound c ν ρ q δ γ)
    (rationalRankOneInitialBound c m t₀ a ν ρ q δ)

attribute [local instance] Classical.propDecidable

theorem rationalRankOneSourceBound_spec
    (c m t₀ : ℕ) (a : ℕ → ℕ) (hc : 0 < c) (hm : 0 < m)
    {ν ρ : ℚ} (hν : 0 < ν) (hρ : 0 < ρ)
    (q : (ℕ → ℕ) → ℕ → ℕ) (hq : ∀ a t, 0 < q a t)
    (δ : (ℕ → ℕ) → ℕ → ℕ → ℚ) (hδ : ∀ a t j, 0 < δ a t j)
    (γ : (ℕ → ℕ) → ℕ → ℚ) (hγ : ∀ a t, 0 < γ a t) :
    let U := rationalRankOneSourceBound c m t₀ a ν ρ q δ γ
    0 < U ∧ SourceStabilizationBound.{u} 1 c m t₀ a q
      (fun b t j => (δ b t j : ℝ)) (fun b t => (γ b t : ℝ)) ν ρ U := by
  have hα : 0 < rationalSourceInitialDiscard ρ :=
    lt_min (by norm_num) (div_pos hρ (by norm_num))
  obtain ⟨_,_,_,_,hξ,hε,_,_,_,_⟩ := rationalRankIterationBudget_spec 3 c hν hρ
  have hhalf : ∀ (_ : ℕ → ℕ) (_ : ℕ), (0 : ℚ) < 1/2 ∧ (1/2 : ℚ) < 1 := by
    intros; norm_num
  have hinit := rationalHostHierarchyOneBound_spec.{u}
    1 m (rationalSourceClassFloor 1 c m t₀ ν) a (by omega) hm
    (by norm_num : (0 : ℚ) < 1) hα q hq δ hδ (fun _ _ => 1/2) hhalf
  have hlower : ∀ z : Fin 3 → ℕ,
      0 < rationalRankOneRepairBound c ν ρ q δ γ z ∧
      HostHierarchyConstructionBound.{u} 1 (rationalSourceRawBound 1 c q γ z)
        (max 1 (z 0)) (max 1 (z 0)) (fun _ => 1)
        (rationalRankRepairTolerance 3 c ν) (rationalRankDiscardTolerance 3 c ν ρ)
        q (fun b t j => (δ b t j : ℝ)) (fun _ _ => 1/2)
        (rationalRankOneRepairBound c ν ρ q δ γ z) := by
    intro z
    have hmz : 0 < max 1 (z 0) := Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
    have hraw : 0 < rationalSourceRawBound 1 c q γ z := by
      unfold rationalSourceRawBound rationalRankSourceBound
        rationalHierarchyFaceRefinementBound rationalFamilyRefinementBound
      exact Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)
    refine ⟨rationalHostHierarchyOneBound_pos _ _ _ _ _ _ _ _ _, ?_⟩
    simpa only [rationalRankOneRepairBound,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using
      rationalHostHierarchyOneBound_spec.{u} _ _ _ _ hraw hmz
        hξ hε q hq δ hδ (fun _ _ => 1/2) hhalf
  have hsteps := sourceStepBoundsWith_of_rational_host_bounds.{u,u,0}
    hc q hq δ γ hγ hν hε (rationalRankOneRepairBound c ν ρ q δ γ) hlower
  exact sourceStabilizationBound_of_rational_bounds.{u} 1 c m t₀ a q δ γ hν hρ
    (rationalRankOneInitialBound c m t₀ a ν ρ q δ)
      (by simpa only [rationalRankOneInitialBound,Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using hinit)
    (rationalRankOneRepairBound c ν ρ q δ γ) hsteps

end SingletonTransfer.Regularity.RankHostGeometry
