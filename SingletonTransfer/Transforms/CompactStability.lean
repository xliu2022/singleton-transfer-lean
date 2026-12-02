module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Uniform stability of a continuous constraint on a compact set -/

@[expose] public section

namespace SingletonTransfer

universe u

/-- If zero constraint deficit forces zero deviation, a positive deficit
tolerance controls the deviation uniformly over the whole compact set. -/
theorem exists_uniform_compact_stability {X : Type u} [TopologicalSpace X]
    {K : Set X} (hK : IsCompact K) {f g : X → ℝ}
    (hf : Continuous f) (hg : Continuous g)
    (hzero : ∀ x ∈ K, f x ≤ 0 → g x = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, f x ≤ δ → g x < η := by
  let B : Set X := K ∩ {x | η ≤ g x}
  have hB : IsCompact B := hK.inter_right (isClosed_le continuous_const hg)
  by_cases hne : B.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hB.exists_isMinOn hne hf.continuousOn
    have hxpos : 0 < f x := by
      apply lt_of_not_ge
      intro h
      have hz := hzero x hx.1 h
      have hy : η ≤ g x := hx.2
      rw [hz] at hy
      exact not_le_of_gt hη hy
    refine ⟨f x / 2, by positivity, ?_⟩
    intro y hy hfbound
    apply lt_of_not_ge
    intro hgy
    have h : f x ≤ f y := hmin ⟨hy, hgy⟩
    linarith only [h, hfbound, hxpos]
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx _
    exact lt_of_not_ge (fun h => hne ⟨x, hx, h⟩)

/-- Any open condition containing every zero-deficit point contains all
sufficiently small-deficit points of the compact domain. -/
theorem exists_uniform_compact_open_stability {X : Type u} [TopologicalSpace X]
    {K U : Set X} (hK : IsCompact K) (hU : IsOpen U) {f : X → ℝ}
    (hf : Continuous f) (hzero : ∀ x ∈ K, f x ≤ 0 → x ∈ U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, f x ≤ δ → x ∈ U := by
  let B : Set X := K ∩ Uᶜ
  have hB : IsCompact B := hK.inter_right hU.isClosed_compl
  by_cases hne : B.Nonempty
  · obtain ⟨x, hx, hmin⟩ := hB.exists_isMinOn hne hf.continuousOn
    have hxpos : 0 < f x := by
      apply lt_of_not_ge
      intro h
      exact hx.2 (hzero x hx.1 h)
    refine ⟨f x / 2, by positivity, ?_⟩
    intro y hy hfbound
    by_contra hyU
    have h : f x ≤ f y := hmin ⟨hy, hyU⟩
    linarith only [h, hfbound, hxpos]
  · refine ⟨1, by norm_num, ?_⟩
    intro x hx _
    by_contra hxU
    exact hne ⟨x, hx, hxU⟩

end SingletonTransfer
