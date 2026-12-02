module

public import SingletonTransfer.Density.Cherry
public import SingletonTransfer.Regularity.HostRankThreeScheduledSourceStabilization
public import SingletonTransfer.Regularity.RankThreeOriginalHostExtraction
public import SingletonTransfer.Regularity.RankThreeReducedDensity
public import SingletonTransfer.Regularity.RankThreeFinalParameters
public import SingletonTransfer.Regularity.RankThreeCherryGeometry

/-!
# Actual-host cherry approximation with few exceptional completion pairs

Every error and cutoff is chosen before the actual host. The completed
source hierarchy gives genuine forbidden-free reduced constituents, and
all but an arbitrarily small fraction of their input pairs have the
required completion degree.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.CherryDensity

open scoped BigOperators
open Regularity Regularity.ComplexPartition Regularity.PartiteComplex
  Regularity.FacePartition Regularity.LocalVertices

universe u v

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]

/-- Both the degree loss and the fraction of exceptional input pairs
are fixed before the actual host and its hierarchy alphabet. -/
theorem nearCompletionReducedApproximation
    (F : ∀ i, KGraph 3 (C i)) (_hF : ∀ i, (F i).edges.Nonempty)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {ε α : ℝ} (hε : 0 < ε) (hα : 0 < α)
    (requested : ℕ) (hrequested : 3 ≤ requested) :
    ∃ error : ℝ, 0 < error ∧ ∃ N : ℕ,
      ∀ n : ℕ, N ≤ n → ∀ G : KGraph 3 (Fin n),
        KGraph.FreeFamily F G → G.TestDense tests d error →
          ∃ M : ℕ, ∃ hM : 0 < M, ∃ B : Face 3 (Fin requested) → Palette 3 (Fin M),
            (∀ e i, ((Finset.univ.filter fun z : Fin 2 → Fin M =>
              Palette.uniformCompletionDegree (B e) i z < d - ε).card : ℝ) ≤ α * (M : ℝ) ^ 2) ∧
            ReducedGraph.FreeFamily F (ReducedGraph.ofConstituents B hM) := by
  classical
  let ζ : ℝ := min (ε / 8) (min (d / 2) (1 / 4))
  have hζ : 0 < ζ := lt_min (div_pos hε (by norm_num))
    (lt_min (half_pos hd) (by norm_num))
  have hζε : ζ ≤ ε / 8 := min_le_left _ _
  have hζquarter : ζ ≤ 1 / 4 := (min_le_right _ _).trans (min_le_right _ _)
  have hζd : ζ ≤ d / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have hζone : ζ < 1 := by linarith only [hζquarter]
  let target := requested
  have htarget : 3 ≤ target := hrequested
  have hdτ : ζ ≤ d := by linarith only [hζd, hd]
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
  let β : ℝ := α * ζ / 2
  have hβ : 0 < β := by dsimp only [β]; positivity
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
  let error : ℝ := β / ((4 * (U : ℝ)) ^ 3 * (U : ℝ) ^ 2)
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
  have herrorBound : error * (n : ℝ) ^ 3 * (S.alphabet : ℝ) ^ 2 ≤ β * (S.order : ℝ) ^ 3 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg n) hscale 3
    have hM : (S.alphabet : ℝ) ≤ U := Nat.cast_le.mpr (S.alphabet_le_complexity.trans hcomplex)
    have hpM := pow_le_pow_left₀ (Nat.cast_nonneg S.alphabet) hM 2
    calc
      _ ≤ error * (4 * (U : ℝ) * S.order) ^ 3 * (U : ℝ) ^ 2 :=
        mul_le_mul (mul_le_mul_of_nonneg_left hp herror.le) hpM
          (pow_nonneg (Nat.cast_nonneg _) _) (by positivity)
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
  obtain ⟨B, hB, hBfree⟩ := parameters.reduce_cherry_geometry hζ hζone G ι₀ S
    hGfree hGdense herror.le hgood (hη _ _) (min_le_left _ _) hηcount hfinalOrder hsuccess
    hθ hperturb hdτ htarget (htargetm.trans hindex) hclean
    (by simpa only [Fintype.card_fin] using herrorBound)
  refine ⟨S.alphabet, S.alphabet_pos, B, ?_, hBfree⟩
  have hD : d - ε ≤ (d - ζ) * (1 - ζ) / (1 + ζ) - ζ := by
    have hratio : d - 3 * ζ ≤ (d - ζ) * (1 - ζ) / (1 + ζ) := by
      apply (le_div_iff₀ (by linarith only [hζ] : 0 < 1 + ζ)).mpr
      have hprod := mul_le_mul_of_nonneg_left hd1 hζ.le
      nlinarith only [hprod, sq_nonneg ζ]
    linarith only [hratio, hζε, hε]
  have hcoef : (β + β) / ζ = α := by
    dsimp only [β]
    field_simp
    ring
  intro e i
  have hsub : (Finset.univ.filter fun z : Fin 2 → Fin S.alphabet =>
      Palette.uniformCompletionDegree (B e) i z < d - ε) ⊆
      (Finset.univ.filter fun z : Fin 2 → Fin S.alphabet =>
        Palette.uniformCompletionDegree (B e) i z < (d - ζ) * (1 - ζ) / (1 + ζ) - ζ) := by
    intro z hz
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2.trans_le hD⟩
  exact (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans (by simpa only [hcoef] using hB e i)

end SingletonTransfer.CherryDensity
