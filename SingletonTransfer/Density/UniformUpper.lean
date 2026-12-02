module

public import SingletonTransfer.Density.UniformReducedUpper
public import SingletonTransfer.Regularity.OriginalHostRankSourceStabilization
public import SingletonTransfer.Regularity.RankGeometryReduction
public import SingletonTransfer.Regularity.RankOriginalHostErrorBudget

/-!
# The full uniform Turán palette characterization in every rank

The actual all-rank construction starts from the entire original host.
Its top tolerance and source edit budget precede every later alphabet.
After the final complexity bound, one positive original coordinate-test
error works for all possible actual hierarchies. Original-edge density,
actual source cleaning and strong embedding then construct the required
dense forbidden-free reduced graph. No regularity, counting, embedding or
reduced-approximation oracle remains in the density characterization.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.UniformDensity

open scoped BigOperators
open Regularity Regularity.ComplexPartition Regularity.PartiteComplex
  Regularity.FacePartition Regularity.LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- Every sufficiently dense forbidden-free original host has an actual
dense forbidden-free reduced graph of each requested size. -/
theorem reducedApproximation_rank
    (r : ℕ) (F : ∀ i, KGraph (r + 2) (C i)) (hr : 1 ≤ r)
    (hF : ∀ i, (F i).edges.Nonempty) : ReducedApproximation F := by
  classical
  intro d _hd0 hd1 ε hε requested
  let ζ : ℝ := min (ε / 16) (1 / 4)
  have hζ : 0 < ζ := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hζε : ζ ≤ ε / 16 := min_le_left _ _
  have hζquarter : ζ ≤ 1 / 4 := min_le_right _ _
  have hζone : ζ < 1 := by linarith only [hζquarter]
  let target := max (r + 2) requested
  have htarget : r + 2 ≤ target := Nat.le_max_left _ _
  have hrequested : requested ≤ target := Nat.le_max_right _ _
  by_cases hdsmall : d < ζ
  · refine ⟨1, by norm_num, 0, ?_⟩
    intro n _ G _ _
    let R : ReducedGraph (r + 2) (Fin target) := {
      size := fun _ => 1
      size_pos := fun _ => by decide
      tuples := fun _ => ∅ }
    refine ⟨target, hrequested, R, ?_, ?_⟩
    · intro e
      simp only [R, Nat.cast_one, Finset.prod_const_one, mul_one,
        Finset.card_empty, Nat.cast_zero]
      linarith only [hdsmall, hζε, hε]
    · rintro i ⟨e⟩
      obtain ⟨X, hX⟩ := hF i
      exact Finset.notMem_empty _ (e.map_edge X hX)
  have hdτ : ζ ≤ d := le_of_not_gt hdsmall
  obtain ⟨parameters⟩ := nonempty_rankEmbeddingParameters.{u, v, 0} r F hr hζ
  let δ := parameters.topError
  have hδ : 0 < δ := parameters.topError_pos
  let θ : ℝ := δ ^ 2 / (2 * (δ + 1))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let ν : ℝ := θ * ζ * (1 - ζ) / (2 * ((target.choose (r + 2) : ℝ) + 1))
  have hν : 0 < ν := by
    have hremaining : 0 < 1 - ζ := sub_pos.mpr hζone
    dsimp only [ν]
    positivity
  have hclean : (target.choose (r + 2) : ℝ) * (ν / (θ * (1 - ζ))) < ζ := by
    have hremaining : 1 - ζ ≠ 0 := ne_of_gt (sub_pos.mpr hζone)
    have heq : ν / (θ * (1 - ζ)) = ζ / (2 * ((target.choose (r + 2) : ℝ) + 1)) := by
      dsimp only [ν]
      field_simp
    rw [heq, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity :
      0 < 2 * ((target.choose (r + 2) : ℝ) + 1))).mpr
    have hprod : 0 ≤ (target.choose (r + 2) : ℝ) * ζ :=
      mul_nonneg (Nat.cast_nonneg _) hζ.le
    nlinarith only [hprod, hζ]
  have hperturb : δ / 2 + θ + θ / δ ≤ δ := by
    have hden : δ + 1 ≠ 0 := ne_of_gt (by linarith only [hδ] : 0 < δ + 1)
    have heq : δ / 2 + θ + θ / δ = δ := by
      dsimp only [θ]
      field_simp
      ring
    exact heq.le
  obtain ⟨U, hU, hcutoff⟩ :=
    RankHostGeometry.exists_original_host_rank_source_stabilization.{0}
      r hr 2 target (by decide)
      parameters.testSchedule parameters.testSchedule_pos
      (parameters.errorSchedule ζ) (parameters.errorSchedule_pos hζ)
      (fun _ _ => δ / 2) (fun _ _ => half_pos hδ) hν (by norm_num : (0 : ℝ) < 1 / 2)
  obtain ⟨N, _hN, hhost⟩ := hcutoff parameters.cutoffSchedule 1 (by decide)
  let error := rankOriginalHostError r U ζ
  have herror : 0 < error := rankOriginalHostError_pos r hU hζ
  refine ⟨error, herror, N, ?_⟩
  intro n hn G hGfree hGdense
  obtain ⟨S, hindex, hcomplex, hgood, hdiscard, _hdiv, hfinalOrder, hsource⟩ :=
    hhost (Fin n) (by simpa only [Fintype.card_fin] using hn) (OriginalHost.edgeColour G)
  have hscale : (n : ℝ) ≤ 2 * U * S.order := by
    simpa only [Fintype.card_fin] using
      S.host_card_le_twice_complexity_order hcomplex hdiscard
  have herrorBound := rankOriginalHostError_mul_pow_le
    r U S.order n S.alphabet hU S.order_pos
    (fun j _ => S.alphabet_pos_all j)
    (fun j _ => (S.alphabet_le_complexity j).trans hcomplex) hζ.le hscale
  obtain ⟨R, hR, hRfree⟩ := parameters.reduce_geometry hr hζ hζone G S
    hGfree hGdense hgood hfinalOrder hsource hθ hperturb hdτ htarget hindex hclean
    (by simpa only [Fintype.card_fin] using herrorBound)
  refine ⟨target, hrequested, R, ?_, hRfree⟩
  have hD : d - ε ≤ ((d - ζ) * (1 - ζ) - ζ - ζ * (1 + ζ)) / (1 + ζ) := by
    apply (le_div_iff₀ (by linarith only [hζ] : 0 < 1 + ζ)).mpr
    have hζd := mul_le_mul_of_nonneg_left hd1 hζ.le
    have hεζ : 0 ≤ ε * ζ := mul_nonneg hε.le hζ.le
    nlinarith only [hζε, hζd, hεζ, hζ]
  intro e
  exact (mul_le_mul_of_nonneg_right hD
    (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))).trans (hR e)

/-- The actual host-to-reduced approximation holds at every uniformity
at least three, without any geometric hypothesis. -/
theorem reducedApproximation {k : ℕ}
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k) :
    ReducedApproximation F := by
  obtain ⟨r, hr, hkr⟩ : ∃ r : ℕ, 1 ≤ r ∧ k = r + 2 :=
    ⟨k - 2, by omega, by omega⟩
  subst k
  exact reducedApproximation_rank r F hr hF

/-- Full uniform Turán density equals deficient face-palette capacity
for every finite forbidden family and every uniformity at least three. -/
theorem density_eq_deficientCapacity {k : ℕ}
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k) :
    density F = Palette.deficientCapacity (Palette.FaceFamily.palette F) :=
  density_eq_deficientCapacity_of_reducedApproximation F hF hk
    (reducedApproximation F hF hk)

/-- A strict palette-capacity surplus forces an actual forbidden copy
in every sufficiently large original host with sufficiently small test error. -/
theorem eventually_embeds_above_capacity {k : ℕ}
    (F : ∀ i, KGraph k (C i)) (hF : ∀ i, (F i).edges.Nonempty) (hk : 3 ≤ k)
    {d : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1)
    (hd : Palette.deficientCapacity (Palette.FaceFamily.palette F) < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ G : KGraph k (Fin n), G.TestDense (TestSystem.completeLayer k) d η →
        ∃ i, Nonempty (KGraph.Embedding (F i) G) :=
  eventually_embeds_above_capacity_of_reducedApproximation F hF hk
    (reducedApproximation F hF hk) hd0 hd1 hd

end SingletonTransfer.UniformDensity
