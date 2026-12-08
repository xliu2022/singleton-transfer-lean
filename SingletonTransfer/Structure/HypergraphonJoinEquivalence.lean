module

public import SingletonTransfer.Structure.HypergraphonJoinHomFormula

/-!
# Injectivity and continuous inversion for actual kernel joins

All statements concern genuine homomorphism integrals on arbitrary vertex
probability spaces. Equality and convergence of their actual join profiles
are exactly equality and convergence of the data profiles when the data mass
is positive.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Filter
open scoped Topology

universe u v w z
variable {k q : ℕ} {Ω : Type u} {Ξ : Type v}
  [MeasurableSpace Ω] [MeasurableSpace Ξ]

theorem homProfile_eq_iff (W : Hypergraphon k Ω) (U : Hypergraphon k Ξ)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    W.homProfile μ = U.homProfile ν ↔
      ∀ A : FiniteGraph k, W.homDensity μ A.2 = U.homDensity ν A.2 := by
  constructor
  · intro h A
    exact congrArg Subtype.val (congrFun h A)
  · intro h
    funext A
    exact Subtype.ext (h A)

/-- Two actual joins are hom-equivalent precisely when their data kernels are. -/
theorem kernelJoin_homDensity_eq_iff (W : Hypergraphon k Ω) (U : Hypergraphon k Ξ)
    (μ : Measure Ω) (ν : Measure Ξ) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (b w : ℝ) (hb : 0 < b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (∀ A : FiniteGraph k,
      (W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) A.2 =
        (U.kernelJoin q).homDensity (kernelJoinMeasure ν q b w) A.2) ↔
      ∀ A : FiniteGraph k, W.homDensity μ A.2 = U.homDensity ν A.2 := by
  let := kernelJoinLabelMeasure_probability b w hb.le hw hmass
  rw [← homProfile_eq_iff, ← homProfile_eq_iff,
    W.homProfile_kernelJoin μ b w hb.le hw hmass,
    U.homProfile_kernelJoin ν b w hb.le hw hmass]
  exact (joinProfile_injective q b w hb hw hmass).eq_iff

variable {J : Type w} {X : J → Type z} [∀ j, MeasurableSpace (X j)]

theorem tendsto_homProfile_iff (U : ∀ j, Hypergraphon k (X j)) (ν : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (ν j)] (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Filter J) :
    Tendsto (fun j => (U j).homProfile (ν j)) L (𝓝 (W.homProfile μ)) ↔
      ∀ A : FiniteGraph k,
        Tendsto (fun j => (U j).homDensity (ν j) A.2) L (𝓝 (W.homDensity μ A.2)) := by
  rw [tendsto_pi_nhds]
  exact forall_congr' (fun A => tendsto_subtype_rng)

/-- The inverse on actual joins is continuous in all homomorphism coordinates. -/
theorem kernelJoin_homDensity_tendsto_iff
    (U : ∀ j, Hypergraphon k (X j)) (ν : ∀ j, Measure (X j))
    [∀ j, IsProbabilityMeasure (ν j)] (W : Hypergraphon k Ω)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (L : Filter J)
    (b w : ℝ) (hb : 0 < b) (hw : 0 ≤ w) (hmass : b + (q : ℝ) * w = 1) :
    (∀ A : FiniteGraph k, Tendsto
      (fun j => ((U j).kernelJoin q).homDensity (kernelJoinMeasure (ν j) q b w) A.2) L
      (𝓝 ((W.kernelJoin q).homDensity (kernelJoinMeasure μ q b w) A.2))) ↔
      ∀ A : FiniteGraph k,
        Tendsto (fun j => (U j).homDensity (ν j) A.2) L (𝓝 (W.homDensity μ A.2)) := by
  let := kernelJoinLabelMeasure_probability b w hb.le hw hmass
  rw [← tendsto_homProfile_iff, ← tendsto_homProfile_iff]
  simp_rw [homProfile_kernelJoin _ _ b w hb.le hw hmass]
  have h := (isClosedEmbedding_joinProfile (k := k) q b w hb hw hmass).isEmbedding.isInducing
  exact h.tendsto_nhds_iff.symm

end SingletonTransfer.Structure.Hypergraphon
