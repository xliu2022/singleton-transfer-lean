module

public import SingletonTransfer.Density.VertexPairReducedUpper
public import SingletonTransfer.Regularity.HostRankThreeScheduledSourceStabilization
public import SingletonTransfer.Regularity.RankThreeOriginalHostExtraction
public import SingletonTransfer.Regularity.RankThreeReducedDensity
public import SingletonTransfer.Regularity.RankThreeFinalParameters
public import SingletonTransfer.Regularity.RankThreeVertexPairGeometry

/-!
# The actual vertex–pair Turán palette characterization

Original vertex–pair tests control unions of low-degree pair-label cells.
The scheduled actual hierarchy and source repair provide uniformly small
irregular mass on the selected cluster triples. Deleting a common small
set of labels yields a minimum-coordinate-degree reduced graph, whose
actual contraction and Ramsey theorem give the coordinate-capacity upper
bound. The palette lower construction supplies the reverse inequality.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.VertexPairDensity

open scoped BigOperators
open Regularity Regularity.ComplexPartition Regularity.PartiteComplex
  Regularity.FacePartition Regularity.LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- The full actual finite host-to-reduced approximation for vertex–pair density, obtained by the constructed geometric stabilization and counting. -/
theorem reducedApproximation
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    ReducedApproximation F := by
  classical
  intro d _hd0 hd1 ε hε requested
  let ζ : ℝ := min (ε / 16) (1 / 4)
  have hζ : 0 < ζ := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hζε : ζ ≤ ε / 16 := min_le_left _ _
  have hζquarter : ζ ≤ 1 / 4 := min_le_right _ _
  have hζone : ζ < 1 := by linarith only [hζquarter]
  let target := max 3 requested
  have htarget : 3 ≤ target := Nat.le_max_left _ _
  have hrequested : requested ≤ target := Nat.le_max_right _ _
  by_cases hdsmall : d < ζ
  · refine ⟨1, by norm_num, 0, ?_⟩
    intro n _ G _ _
    let R : ReducedGraph 3 (Fin target) := {
      size := fun _ => 1
      size_pos := fun _ => by decide
      tuples := fun _ => ∅ }
    refine ⟨target, hrequested, R, ?_, ?_⟩
    · intro e i a
      have hzero := (R.coordinateDegree_mem_Icc e i a).1
      linarith only [hzero, hdsmall, hζε, hε]
    · rintro i ⟨e⟩
      obtain ⟨X, hX⟩ := hF i
      exact Finset.notMem_empty _ (e.map_edge X hX)
  have hdτ : ζ ≤ d := le_of_not_gt hdsmall
  obtain ⟨parameters⟩ := nonempty_rankThreeEmbeddingParameters F hζ
  let δ := parameters.topError
  have hδ : 0 < δ := parameters.topError_pos
  let ηembed := parameters.lowerError
  have hηembed := parameters.lowerError_pos
  let Q := parameters.tests
  have hQ := parameters.tests_pos
  let Nembed := parameters.cutoff
  let q (M _t : ℕ) := Q M
  let η (M t : ℕ) : ℝ :=
    min (ηembed M) (rankTwoFinalCountingError (max 1 M) t ζ)
  have hη (M t : ℕ) : 0 < η M t := lt_min (hηembed M)
    (rankTwoFinalCountingError_pos
      (Nat.zero_lt_one.trans_le (Nat.le_max_left _ _)) t hζ)
  let γ (_M _t : ℕ) : ℝ := δ / 2
  let θ : ℝ := δ ^ 2 / (2 * (δ + 1))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let β : ℝ := ζ ^ 2 / (12 * ((target.choose 3 : ℝ) + 1))
  have hβ : 0 < β := by dsimp only [β]; positivity
  have hdelete : 3 * (target.choose 3 : ℝ) * ((β + β) / ζ) ≤ ζ := by
    have heq : (β + β) / ζ = ζ / (6 * ((target.choose 3 : ℝ) + 1)) := by
      dsimp only [β]
      field_simp
      ring
    rw [heq, ← mul_div_assoc]
    apply (div_le_iff₀ (by positivity : 0 < 6 * ((target.choose 3 : ℝ) + 1))).mpr
    have hp : 0 ≤ (target.choose 3 : ℝ) * ζ := by positivity
    nlinarith only [hp, hζ]
  let ν : ℝ := θ * β / (2 * ((target.choose 3 : ℝ) + 1))
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hclean : (target.choose 3 : ℝ) * (ν / θ) < β := by
    have heq : ν / θ = β / (2 * ((target.choose 3 : ℝ) + 1)) := by
      dsimp only [ν]
      field_simp
    rw [heq, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * ((target.choose 3 : ℝ) + 1))).mpr
    have hprod : 0 ≤ (target.choose 3 : ℝ) * β := mul_nonneg (Nat.cast_nonneg _) hβ.le
    nlinarith only [hprod, hβ]
  have hperturb : δ / 2 + θ + θ / δ ≤ δ := by
    have hden : δ + 1 ≠ 0 := ne_of_gt (by linarith only [hδ] : 0 < δ + 1)
    have heq : δ / 2 + θ + θ / δ = δ := by
      dsimp only [θ]
      field_simp
      ring
    exact heq.le
  obtain ⟨m₀, hm₀, hclasses⟩ :=
    PairHostGeometry.exists_host_rankThree_scheduled_source_stabilization.{0}
      2 (fun _ => 1) (by decide) q (fun M _ => hQ M) η hη
      γ (fun _ _ => half_pos hδ) hν (by norm_num : (0 : ℝ) < 1 / 2)
  let m := max m₀ target
  have hm : m₀ ≤ m := Nat.le_max_left _ _
  have htargetm : target ≤ m := Nat.le_max_right _ _
  have hmpos : 0 < m := (by decide : 0 < 3).trans_le (hm₀.trans hm)
  obtain ⟨U, hU, hcutoff⟩ := hclasses m hm
  obtain ⟨N₀, hN₀, hhost⟩ := hcutoff (fun M _ => Nembed M) 1 (by decide)
  let error : ℝ := β / (4 * (U : ℝ)) ^ 3
  have herror : 0 < error := by dsimp only [error]; positivity
  refine ⟨error, herror, m * (N₀ + 1), ?_⟩
  intro n hn G hGfree hGdense
  let order := n / m
  have horder : N₀ + 1 ≤ order := by
    apply (Nat.le_div_iff_mul_le hmpos).mpr
    simpa only [Nat.mul_comm] using hn
  have horderpos : 0 < order := lt_of_lt_of_le (Nat.succ_pos _) horder
  let V₀ (_ : Fin m) := Fin order
  let : DecidableEq (Sigma V₀) := fun x y =>
    @Sigma.instDecidableEqSigma (Fin m) V₀ inferInstance
      (fun _ a b => Classical.propDecidable (a = b)) x y
  have hsize₀ : ∀ i, Fintype.card (V₀ i) = order := fun _ => Fintype.card_fin _
  have hcard₀ : Fintype.card (Sigma V₀) = m * order := by
    rw [Fintype.card_sigma]
    simp only [hsize₀, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_id]
  have hcard₀le : Fintype.card (Sigma V₀) ≤ Fintype.card (Fin n) := by
    rw [hcard₀, Fintype.card_fin]
    exact Nat.mul_div_le n m
  obtain ⟨ι₀⟩ := Function.Embedding.nonempty_of_card_le hcard₀le
  let H (E : Finset (Sigma V₀)) : Fin 2 := OriginalHost.edgeColour G (E.image ι₀)
  obtain ⟨S, hindex, hcomplex, hgood, _hroot, hdiscard, _hdiv, hfinalOrder, hsuccess⟩ :=
    hhost order (Nat.le_succ N₀ |>.trans horder) V₀ hsize₀
      (Labeling.rankOne V₀ (a := fun _ => 1) rfl) H
  have hhalf : (n : ℝ) ≤ 2 * Fintype.card (Sigma V₀) := by
    have hn' := original_order_le_twice_equal_blocks n m hmpos horderpos
    have hn'' : n ≤ 2 * Fintype.card (Sigma V₀) := by
      simpa only [hcard₀] using hn'
    exact_mod_cast hn''
  have hscale := S.original_order_le_four_final_order hhalf hdiscard hcomplex
  have herrorBound : error * (n : ℝ) ^ 3 ≤ β * (S.order : ℝ) ^ 3 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg n) hscale 3
    calc
      _ ≤ error * (4 * (U : ℝ) * S.order) ^ 3 :=
        mul_le_mul_of_nonneg_left hp herror.le
      _ = _ := by
        dsimp only [error]
        have hUne : (U : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hU)
        field_simp
  have hmax : max 1 S.alphabet = S.alphabet := Nat.max_eq_right S.alphabet_pos
  have hηcount : η S.alphabet (Fintype.card S.Index) ≤
      rankTwoFinalCountingError S.alphabet (Fintype.card S.Index) ζ := by
    simpa only [η, hmax] using
      (min_le_right (ηembed S.alphabet)
        (rankTwoFinalCountingError (max 1 S.alphabet) (Fintype.card S.Index) ζ))
  obtain ⟨R, hR, hRfree⟩ := parameters.reduce_coordinate_geometry hζ hζone G ι₀ S
    hGfree hGdense hgood (hη _ _) (min_le_left _ _) hηcount hfinalOrder hsuccess
    hθ hperturb hdτ htarget (htargetm.trans hindex) hclean
    (by simpa only [Fintype.card_fin] using herrorBound) hdelete
  refine ⟨target, hrequested, R, ?_, hRfree⟩
  have hD : d - ε ≤ (d - ζ) * (1 - ζ) / (1 + ζ) - ζ - 3 * ζ := by
    have hratio : d - 3 * ζ ≤ (d - ζ) * (1 - ζ) / (1 + ζ) := by
      apply (le_div_iff₀ (by linarith only [hζ] : 0 < 1 + ζ)).mpr
      have hζd := mul_le_mul_of_nonneg_left hd1 hζ.le
      nlinarith only [hζd, sq_nonneg ζ]
    linarith only [hratio, hζε, hε]
  exact hR.mono hD

/-- The vertex–pair density of every finite forbidden family equals its
actual deficient coordinate-degree palette capacity. -/
theorem density_eq_deficientCoordinateCapacity
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    density F = Palette.deficientCoordinateCapacity (Palette.FaceFamily.palette F) :=
  density_eq_deficientCoordinateCapacity_of_reducedApproximation F hF
    (reducedApproximation F hF)

end SingletonTransfer.VertexPairDensity
