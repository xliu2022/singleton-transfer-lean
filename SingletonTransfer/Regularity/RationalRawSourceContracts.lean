module

public import SingletonTransfer.Regularity.RationalRawSourceParameters
public import SingletonTransfer.Regularity.BoundedRankSourceRebalance

/-! Exact numerical contracts for the actual rational raw-source bound. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.ComplexPartition

universe u v
attribute [local instance] Classical.propDecidable

theorem rationalRawRefinementContract (k c q t : ℕ) (a : ℕ → ℕ)
    (ha1 : a 1 = 1) (ha : ∀ j ∈ Finset.Icc 2 (k-1), 0 < a j)
    {σ γ : ℚ} (hσ : σ < 1) (hγ : 0 < γ) :
    let δraw : ℝ := rationalRawSourceTolerance k c t a σ γ
    let T := rationalRankSourceBound k c q t a σ γ
    0 < T ∧ HierarchyFaceRefinementAt.{u,v} k t c q T a δraw := by
  obtain ⟨hT,hbuild⟩ := rationalHierarchyFaceRefinementBound_spec.{u,v} k t c q a
    (rationalRawSourceTolerance_pos k c t a ha1 ha hσ hγ)
  refine ⟨hT,?_⟩
  intro I instI instOrder hI V instV instNonempty P f
  obtain ⟨A,hAP,hcapture,hsize,hweak⟩ := hbuild I hI V P f
  refine ⟨A,hAP,hcapture,hsize,?_⟩
  intro j e
  exact hweak j e

theorem rationalRawEnergyContract (k c q t T : ℕ) (a : ℕ → ℕ)
    (hk : 2 ≤ k) (hc : 0 < c) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 (k-1), 0 < a j)
    {σ γ ν : ℚ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    CardinalEnergyCostAt.{u,v,0,0} c k (T^k) q t γ ν
      (boundedProfileDensityFloor t (k-1) a σ) (rationalRawSourceTolerance k c t a σ γ) := by
  have hσR : (σ : ℝ) < 1 := by exact_mod_cast hσ
  have hγR : (0 : ℝ) < γ := Rat.cast_pos.mpr hγ
  have hνR : (0 : ℝ) < ν := Rat.cast_pos.mpr hν
  have hρ := boundedProfileDensityFloor_pos t (k-1) a ha1 ha hσR
  rw [rationalRawSourceTolerance_cast]
  exact (explicit_cardinal_uniform_energy_cost_rebalance.{u,v,0,0}
    c k hc (by omega) hγR hνR hρ).2 (T^k) q t

theorem rationalRawSourceContracts (k c q t : ℕ) (a : ℕ → ℕ)
    (hk : 2 ≤ k) (hc : 0 < c) (ha1 : a 1 = 1)
    (ha : ∀ j ∈ Finset.Icc 2 (k-1), 0 < a j)
    {σ γ ν : ℚ} (hσ : σ < 1) (hγ : 0 < γ) (hν : 0 < ν) :
    let δraw : ℝ := rationalRawSourceTolerance k c t a σ γ
    let T := rationalRankSourceBound k c q t a σ γ
    0 < T ∧ HierarchyFaceRefinementAt.{u,v} k t c q T a δraw ∧
      CardinalEnergyCostAt.{u,v,0,0} c k (T^k) q t γ ν
        (boundedProfileDensityFloor t (k-1) a σ) δraw := by
  have h := rationalRawRefinementContract.{u,v} k c q t a ha1 ha hσ hγ
  exact ⟨h.1,h.2,rationalRawEnergyContract k c q t _ a hk hc ha1 ha hσ hγ hν⟩

end SingletonTransfer.Regularity.ComplexPartition
