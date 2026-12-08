module

public import SingletonTransfer.Structure.SamplingZeroClassIdentification

/-! # The actual finite extremal partition, starting only from extremality -/

@[expose] public section

noncomputable section
set_option maxHeartbeats 1200000
namespace SingletonTransfer.Structure.Hypergraphon

open MeasureTheory Sampling Filter Set Palette
open scoped Topology unitInterval

universe u v w z
variable {n : ℕ} {Ω : Type u} [MeasurableSpace Ω]

attribute [local instance] Classical.propDecidable

/-- Relabelling the single forbidden graph permits the complete stationarity
and zero-class theorems to be applied to any finite vertex type. -/
theorem stationary_zeroClasses_of_extremal_single
    {V : Type v} [Fintype V] [DecidableEq V]
    (W : Hypergraphon (n+3) Ω) (H : KGraph (n+3) V) (hHedge : H.edges.Nonempty)
    (μ : Measure Ω) [IsProbabilityMeasure μ] (hfree : W.homDensity μ H = 0)
    (hext : W.edgeDensity μ = OrdinaryDensity.density (fun _ : Unit => H)) :
    (∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
      W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) ∧
    ∃ (J : Type u) (_ : Countable J) (A : J → Set Ω),
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i)) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂pairCompletionMeasure μ,
        (∃ i, x ∈ A i ∧ y ∈ A i) → W.value (pairCoordinates x y z) = 0) := by
  let e := Fintype.equivFin V
  let G := H.relabel e
  let Tests : Unit → FiniteGraph (n+3) := fun _ => ⟨Fintype.card V, G⟩
  have hG : G.edges.Nonempty := by
    obtain ⟨s, hs⟩ := hHedge
    exact ⟨s.image e, (H.relabelEmbedding e).map_edge s hs⟩
  have hzero : W.homDensity μ G = 0 := by
    rw [W.homDensity_relabel H e μ]
    exact hfree
  have hπ := OrdinaryDensity.density_single_eq_of_homs G H hG hHedge
    (H.relabelInverseEmbedding e).toHom (H.relabelEmbedding e).toHom
  have hext' : W.edgeDensity μ = OrdinaryDensity.density (fun i => (Tests i).2) :=
    hext.trans hπ.symm
  exact ⟨W.conditionalPairDensity_eq_pairKernel_ae_of_extremal Tests μ (fun _ => hG)
      (fun _ => hzero) hext',
    W.zero_class_decomposition_of_extremal Tests () μ (fun _ => hG) (fun _ => hzero) hext'⟩

variable {ι : Type w} {C : ι → Type z}
  [Fintype ι] [Nonempty ι] [∀ i, Fintype (C i)] [∀ i, DecidableEq (C i)]

/-- The first half of the extremal classification, with no stationary,
zero-class, finiteness, or sample-convergence assumptions: there are exactly
`q` positive classes, each of the genuine optimizing mass. -/
theorem exists_finite_zeroClasses_of_extremal
    (F : ∀ i, KGraph (n+3) (C i)) (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (hq : forbiddenThreshold (n+3) C ≤ q)
    (W : Hypergraphon (n+3) Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hH : W.homDensity μ (forbiddenGraph F hF (by omega) q hq) = 0)
    (hext : W.edgeDensity μ =
      OrdinaryDensity.density (fun _ : Unit => forbiddenGraph F hF (by omega) q hq)) :
    ∃ center : ℝ, ∃ A : Fin q → Set Ω,
      center ∈ Ioo (0 : ℝ) 1 ∧
      phiObjectiveSlope q (n+3) (OrdinaryDensity.density F) center = 0 ∧
      (∀ i, MeasurableSet (A i) ∧ 0 < μ (A i) ∧ μ.real (A i) = center / q) ∧
      Pairwise (fun i j => Disjoint (A i) (A j)) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, W.pairKernel μ x y = 0 ↔ ∃ i, x ∈ A i ∧ y ∈ A i) ∧
      (∀ᵐ x ∂μ, ∀ᵐ y ∂μ, ∀ᵐ z ∂pairCompletionMeasure μ,
        (∃ i, x ∈ A i ∧ y ∈ A i) → W.value (pairCoordinates x y z) = 0) ∧
      (∀ᵐ p : (Ω × Ω) × I ∂(μ.prod μ).prod (volume : Measure I),
        W.conditionalPairDensity μ p.1.1 p.1.2 p.2 = W.pairKernel μ p.1.1 p.1.2) := by
  have hnum := proposition_2_3.{w, z, 0} F hF (by omega) q hq
  have hthreshold : (n+1)*(n+2) < q := by
    simpa only [show n+3-1 = n+2 by omega, show n+3-2 = n+1 by omega, Nat.mul_comm]
      using hnum.2.1
  obtain ⟨center, hc, _, hslope, _⟩ := exists_phi_maximizer_interior q (n+1) hnum.1 hthreshold
    (ordinaryDensity_lt_one F hF)
  obtain ⟨hstation, J, hcount, B, hB, hdisj, hzero, hvanish⟩ :=
    W.stationary_zeroClasses_of_extremal_single (forbiddenGraph F hF (by omega) q hq)
      hnum.2.2.2.2.1 μ hH hext
  let : Countable J := hcount
  obtain ⟨⟨e⟩, hmass⟩ := zeroClass_masses_eq_of_extremal F hF q hq W μ hH hext
    B (fun i => (hB i).1) (fun i => (hB i).2) hdisj hzero hstation hc hslope
  let A : Fin q → Set Ω := fun i => B (e.symm i)
  have he (x y : Ω) : (∃ i, x ∈ B i ∧ y ∈ B i) ↔ ∃ i, x ∈ A i ∧ y ∈ A i := by
    constructor
    · rintro ⟨i, hi⟩
      exact ⟨e i, by simpa only [A, Equiv.symm_apply_apply] using hi⟩
    · rintro ⟨i, hi⟩
      exact ⟨e.symm i, hi⟩
  refine ⟨center, A, hc, hslope,
    fun i => ⟨(hB _).1, (hB _).2, hmass _⟩,
    fun i j hij => hdisj (fun h => hij (e.symm.injective h)), ?_, ?_, hstation⟩
  · filter_upwards [hzero] with x hx
    filter_upwards [hx] with y hy
    exact hy.trans (he x y)
  · filter_upwards [hvanish] with x hx
    filter_upwards [hx] with y hy
    filter_upwards [hy] with z hz
    exact fun h => hz ((he x y).mpr h)

end SingletonTransfer.Structure.Hypergraphon
