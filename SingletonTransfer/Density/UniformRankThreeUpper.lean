module

public import SingletonTransfer.Density.UniformReducedUpper
public import SingletonTransfer.Regularity.HostRankThreeScheduledSourceStabilization
public import SingletonTransfer.Regularity.RankThreeOriginalHostExtraction
public import SingletonTransfer.Regularity.RankThreeReducedDensity
public import SingletonTransfer.Regularity.RankThreeFinalParameters
public import SingletonTransfer.Regularity.RankThreeGeometryReduction

/-!
# The actual uniform Turán palette characterization in rank three

An arbitrary large original host is restricted to equal initial blocks.
The scheduled source-stabilization theorem constructs the final actual
pair hierarchy, before any actual source is supplied. Original-coordinate
tests give the triple edge counts, and edit stability returns regularity
to those original edges. Actual cleaning, extraction and strong embedding
then supply a forbidden-free dense reduced graph. No regularity or
embedding oracle is an assumption of the final density equality.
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

/-- The full actual finite host-to-reduced approximation in uniform rank
three, obtained by the constructed geometric stabilization and counting. -/
theorem reducedApproximation_rankThree
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    ReducedApproximation F := by
  classical
  intro d _hd0 hd1 ε hε requested
  let ζ : ℝ := min (ε / 8) (1 / 4)
  have hζ : 0 < ζ := lt_min (div_pos hε (by norm_num)) (by norm_num)
  have hζε : ζ ≤ ε / 8 := min_le_left _ _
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
    · intro e
      simp only [R, Nat.cast_one, Finset.prod_const_one, mul_one,
        Finset.card_empty, Nat.cast_zero]
      linarith only [hdsmall, hζε, hε]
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
  let ν : ℝ := θ * ζ / (2 * ((target.choose 3 : ℝ) + 1))
  have hν : 0 < ν := by dsimp only [ν]; positivity
  have hclean : (target.choose 3 : ℝ) * (ν / θ) < ζ := by
    have heq : ν / θ = ζ / (2 * ((target.choose 3 : ℝ) + 1)) := by
      dsimp only [ν]
      field_simp
    rw [heq, ← mul_div_assoc]
    apply (div_lt_iff₀ (by positivity : 0 < 2 * ((target.choose 3 : ℝ) + 1))).mpr
    have hprod : 0 ≤ (target.choose 3 : ℝ) * ζ := mul_nonneg (Nat.cast_nonneg _) hζ.le
    nlinarith only [hprod, hζ]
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
  let error : ℝ := ζ / (4 * (U : ℝ)) ^ 3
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
  have herrorBound : error * (n : ℝ) ^ 3 ≤ ζ * (S.order : ℝ) ^ 3 := by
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
  obtain ⟨R, hR, hRfree⟩ := parameters.reduce_geometry hζ hζone G ι₀ S
    hGfree hGdense hgood (hη _ _) (min_le_left _ _) hηcount hfinalOrder hsuccess
    hθ hperturb hdτ htarget (htargetm.trans hindex) hclean
    (by simpa only [Fintype.card_fin] using herrorBound)
  refine ⟨target, hrequested, R, ?_, hRfree⟩
  have hD : d - ε ≤ (d - ζ - ζ - ζ) / (1 + ζ) := by
    apply (le_div_iff₀ (by linarith only [hζ] : 0 < 1 + ζ)).mpr
    have hζd := mul_le_mul_of_nonneg_left hd1 hζ.le
    have hεζ : 0 ≤ ε * ζ := mul_nonneg hε.le hζ.le
    nlinarith only [hζε, hζd, hεζ, hζ]
  intro e
  exact (mul_le_mul_of_nonneg_right hD
    (Finset.prod_nonneg (fun _ _ => Nat.cast_nonneg _))).trans (hR e)

/-- The full uniform rank-three density equals the deficient face-palette
capacity, with no geometric interface remaining as a hypothesis. -/
theorem density_eq_deficientCapacity_rankThree
    (F : ∀ i, KGraph 3 (C i)) (hF : ∀ i, (F i).edges.Nonempty) :
    density F = Palette.deficientCapacity (Palette.FaceFamily.palette F) :=
  density_eq_deficientCapacity_of_reducedApproximation F hF (by decide)
    (reducedApproximation_rankThree F hF)

end SingletonTransfer.UniformDensity
