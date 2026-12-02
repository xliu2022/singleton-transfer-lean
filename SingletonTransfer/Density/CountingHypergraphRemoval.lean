module

public import SingletonTransfer.Density.RemovalThresholds
public import SingletonTransfer.Regularity.SourceStabilizationBound

/-! A displayed forward source bound gives a displayed actual removal
threshold, using the supplied proved counted-lift parameters. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.KGraph

open scoped BigOperators
open Regularity Regularity.ComplexPartition Regularity.PartiteComplex
  Regularity.LocalVertices Regularity.VertexRefinement
attribute [local instance] Classical.propDecidable

theorem partiteRemovalAt_of_counting_sourceBound (r h : ℕ)
    (F : KGraph (r+2) (Fin h)) (hF : F.edges.Nonempty)
    {ε ζ : ℝ} (hζ : 0 < ζ) (hζparent : ζ*(h : ℝ) ≤ 1/4)
    (hζbudget : (((r+2 : ℕ) : ℝ)+2)*ζ*(h : ℝ)^(r+2) ≤ ε)
    (parameters : RankCountingParameters.{0,0} r F ζ)
    {U : ℕ} (hU : 0 < U)
    (hbound : RankHostGeometry.SourceStabilizationBound.{0} r 2 h h (fun _ => 1)
      (fun a _ => parameters.tests a) (fun a _ _ => parameters.lowerError a)
      (fun _ _ => parameters.topError/2)
      ((parameters.topError^2/(2*(parameters.topError+1)))*ζ) ζ U) :
    PartiteRemovalAt F ε (originalHostCopyCoefficient F U ζ/2) := by
  classical
  have hkh : r + 2 ≤ h := by
    obtain ⟨X, hX⟩ := hF
    have hc := Finset.card_le_univ X
    simpa only [F.uniform X hX, Fintype.card_fin] using hc
  have hh : 0 < h := (by omega : 0 < r + 2).trans_le hkh
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hhOne : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh
  have hζhalf : ζ ≤ 1/2 := by
    have hm := mul_le_mul_of_nonneg_left hhOne hζ.le
    nlinarith only [hm, hζparent]
  let δtop := parameters.topError
  have hδtop : 0 < δtop := parameters.topError_pos
  let θ : ℝ := δtop ^ 2 / (2 * (δtop + 1))
  have hθ : 0 < θ := by dsimp only [θ]; positivity
  let ν := θ * ζ
  have hν : 0 < ν := mul_pos hθ hζ
  have hνdiv : ν / θ = ζ := by dsimp only [ν]; field_simp
  have hperturb : δtop / 2 + θ + θ / δtop ≤ δtop := by
    have hden : δtop + 1 ≠ 0 := ne_of_gt (by linarith only [hδtop] : 0 < δtop + 1)
    have heq : δtop / 2 + θ + θ / δtop = δtop := by
      dsimp only [θ]
      field_simp
      ring
    exact heq.le
  obtain ⟨N, hN, hhost⟩ := hbound (fun a _ => parameters.cutoff a) 1 (by decide)
  let copyBound := originalHostCopyCoefficient F U ζ
  have hcopyBound : 0 < copyBound := originalHostCopyCoefficient_pos F hU hζ
  refine ⟨N, hN, ?_⟩
  intro n hn G hcross hcopies
  have hnpos : 0 < n := hN.trans_le hn
  let V₀ (_ : Fin h) := Fin n
  let : DecidableEq (Sigma V₀) := fun x y =>
    @Sigma.instDecidableEqSigma (Fin h) V₀ inferInstance
      (fun _ a b => Classical.propDecidable (a = b)) x y
  have hcopies' : ((partiteEmbeddingFunctions F G).card : ℝ) ≤ (copyBound / 2) * (n : ℝ) ^ h := by
    convert hcopies using 1
    congr 2
    exact partiteEmbeddingFunctions_decidableEq_eq _ _ F G
  have hsize : ∀ i : Fin h, Fintype.card (V₀ i) = n := fun _ => Fintype.card_fin _
  obtain ⟨S, parent, coordinate, hmap, _hinj, _hindex, hcomplex, hgood, _hroot,
    hdiscard, _hdiv, horder, hsource⟩ :=
    hhost n hn (Fin h) (Fintype.card_fin h) V₀ hsize
      (Labeling.rankOne V₀ (a := fun _ => 1) rfl) (OriginalHost.edgeColour G)
  have hparent (x : Sigma S.Vertex) : (S.embedding x).fst = parent x.fst := by
    rw [← hmap]
    rfl
  have hparentSurj : Function.Surjective parent :=
    parent_surjective_of_small_discard S.embedding parent hparent hnpos hsize
      (by simpa only [Fintype.card_fin] using
        (show ζ * (h : ℝ) < 1 by linarith only [hζparent])) hdiscard
  have hcard : Fintype.card (Sigma V₀) = h * n := by
    rw [Fintype.card_sigma]
    simp only [hsize, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_id]
  have hnHost : (n : ℝ) ≤ Fintype.card (Sigma V₀) := by
    rw [hcard, Nat.cast_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right hhOne (Nat.cast_nonneg n)
  have hscale : (n : ℝ) ≤ 2 * U * S.order := hnHost.trans
    (S.host_card_le_twice_complexity_order hcomplex (hdiscard.mono hζhalf))
  have hcountBound := originalHostCopyCoefficient_mul_pow_le F S.alphabet hU
    S.alphabet_pos_all (fun j => (S.alphabet_le_complexity j).trans hcomplex) hζ hscale
  have hsmall : ((partiteEmbeddingFunctions F G).card : ℝ) <
      fixedBoundaryCopyCoefficient F S.alphabet ζ * (S.order : ℝ) ^ Fintype.card (Fin h) := by
    have hstrict : (copyBound / 2) * (n : ℝ) ^ h < copyBound * (n : ℝ) ^ h :=
      mul_lt_mul_of_pos_right (half_lt_self hcopyBound) (pow_pos (Nat.cast_pos.mpr hnpos) h)
    exact (hcopies'.trans_lt hstrict).trans_le
      (by simpa only [Fintype.card_fin] using hcountBound)
  have hfree := parameters.cleanedGraph_partite_free S parent hparent hparentSurj G
    hgood horder hsmall
  refine ⟨S.cleanedGraph G (parameters.tests S.alphabet) parameters.topError ζ,
    S.cleanedGraph_subset G _ _ _, ?_, ?_⟩
  · convert hfree using 1
    exact partiteEmbeddingFunctions_decidableEq_eq _ _ F _
  · have hdelete := S.card_removed_cleanedGraph_le parent hparent G hcross
      ((RankHostGeometry.sourceSuccess_edgeColour_decidableEq_iff
        _ _ _ _ S G (parameters.tests S.alphabet) (δtop / 2) ν).mp hsource)
      hdiscard hν.le (half_le_self hδtop.le) hδtop hθ hperturb hζ.le
    rw [hνdiv, hcard, Nat.cast_mul] at hdelete
    calc
      _ ≤ (((r + 2 : ℕ) : ℝ) * ζ + ζ + ζ) * ((h : ℝ) * n) ^ (r + 2) := by
        convert hdelete using 1
        congr 1
        exact RankHostGeometry.card_removed_cleanedGraph_decidableEq_eq _ _ _ _ S G _ _ _
      _ = ((((r + 2 : ℕ) : ℝ) + 2) * ζ * (h : ℝ) ^ (r + 2)) * (n : ℝ) ^ (r + 2) := by
        rw [mul_pow]
        ring
      _ ≤ ε * (n : ℝ) ^ (r + 2) :=
        mul_le_mul_of_nonneg_right hζbudget (pow_nonneg (Nat.cast_nonneg n) _)

end SingletonTransfer.KGraph
