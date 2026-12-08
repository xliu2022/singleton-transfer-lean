module

public import SingletonTransfer.Structure.StationarityVertexTilt
public import SingletonTransfer.Structure.HypergraphonKernelFubini
public import Mathlib.Logic.Equiv.Fintype

/-! # Exchangeability identifies the vertex variation coefficients -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Stationarity
open scoped BigOperators

universe u v
variable {k : ℕ} {Ω : Type u} [MeasurableSpace Ω]

/-- The actual mixed moment for a selected set of edge vertices. -/
def vertexMoment (W : Hypergraphon k Ω) (μ : Measure Ω) (g : Ω → ℝ) (S : Finset (Fin k)) : ℝ :=
  ∫ x, W.value x * ∏ i ∈ S, g (x.1 i) ∂coordinateMeasure μ

/-- Kernel symmetry and product-law invariance make equal-size mixed moments identical. -/
theorem vertexMoment_eq_of_card_eq (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) {S T : Finset (Fin k)} (hcard : S.card = T.card) :
    W.vertexMoment μ g S = W.vertexMoment μ g T := by
  obtain ⟨perm, hperm⟩ := Equiv.Perm.exists_map_finset_eq S T hcard
  have he (x : Coordinates k (Fin k) Ω) :
      W.value (restrict perm.toEmbedding x) *
        (∏ i ∈ S, g ((restrict perm.toEmbedding x).1 i)) =
      W.value x * ∏ i ∈ T, g (x.1 i) := by
    rw [W.symmetric, ← hperm, Finset.prod_map]
    rfl
  have hi := integral_restrict_equiv perm μ
    (fun x : Coordinates k (Fin k) Ω => W.value x * ∏ i ∈ S, g (x.1 i))
  simpa only [he, vertexMoment] using hi.symm

/-- The coefficient of degree `d` has exactly `choose k d` equal summands. -/
theorem sum_vertexMoment_card (W : Hypergraphon k Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (g : Ω → ℝ) (T : Finset (Fin k)) (d : ℕ) (hT : T.card = d) :
    (∑ S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = d),
      W.vertexMoment μ g S) = (k.choose d : ℝ) * W.vertexMoment μ g T := by
  have he : (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = d) =
      (Finset.univ : Finset (Fin k)).powersetCard d := by
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ]
  calc
    _ = ∑ _S ∈ (Finset.univ : Finset (Finset (Fin k))).filter (fun S => S.card = d),
        W.vertexMoment μ g T := by
      apply Finset.sum_congr rfl
      intro S hS
      exact W.vertexMoment_eq_of_card_eq μ g ((Finset.mem_filter.mp hS).2.trans hT.symm)
    _ = (k.choose d : ℝ) * W.vertexMoment μ g T := by
      rw [Finset.sum_const, he, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      simp

variable {n : ℕ} {V : Type v} [Fintype V] [DecidableEq V]

/-- In particular, the one-vertex moment is zero and the distinct-pair moment is nonpositive. -/
theorem vertexTilt_first_second_moments (W : Hypergraphon (n+2) Ω) (μ : Measure Ω)
    [IsProbabilityMeasure μ] (H : KGraph (n+2) V) (hfree : W.homDensity μ H = 0)
    (hmax : ∀ ν : Measure Ω, IsProbabilityMeasure ν → ν ≪ μ →
      W.homDensity ν H = 0 → W.edgeDensity ν ≤ W.edgeDensity μ)
    (g : Ω → ℝ) (hgm : Measurable g) (hgi : Integrable g μ)
    (hmean : (∫ x, g x ∂μ) = 0) {M : ℝ} (hM : 0 < M) (hgb : ∀ x, |g x| ≤ M) :
    (∫ x : Coordinates (n+2) (Fin (n+2)) Ω, W.value x * g (x.1 0) ∂coordinateMeasure μ) = 0 ∧
    (∫ x : Coordinates (n+2) (Fin (n+2)) Ω,
      W.value x * (g (x.1 0) * g (x.1 1)) ∂coordinateMeasure μ) ≤ 0 := by
  obtain ⟨h₁, h₂⟩ := W.vertexTilt_stationarity μ H hfree hmax g hgm hgi hmean hM hgb
  change (∑ S ∈ _, W.vertexMoment μ g S) = 0 at h₁
  change (∑ S ∈ _, W.vertexMoment μ g S) ≤ 0 at h₂
  rw [W.sum_vertexMoment_card μ g {0} 1 (by simp)] at h₁
  have h01 : (0 : Fin (n+2)) ≠ 1 := Fin.zero_ne_one
  rw [W.sum_vertexMoment_card μ g {0, 1} 2 (by simp [h01])] at h₂
  have hk : (0 : ℝ) < n+2 := by positivity
  have hchoose : (0 : ℝ) < ((n+2).choose 2 : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : 2 ≤ n+2)
  constructor
  · have hm : W.vertexMoment μ g {0} = 0 := by
      rw [Nat.choose_one_right] at h₁
      exact (mul_eq_zero.mp h₁).resolve_left (ne_of_gt (by exact_mod_cast hk))
    simpa [vertexMoment] using hm
  · have hm : W.vertexMoment μ g {0, 1} ≤ 0 := by
      nlinarith only [h₂, hchoose]
    simpa [vertexMoment, h01] using hm

end SingletonTransfer.Structure.Hypergraphon
