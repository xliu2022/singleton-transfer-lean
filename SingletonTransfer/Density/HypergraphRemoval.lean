module

public import SingletonTransfer.Density.Removal
public import SingletonTransfer.Hypergraph.PartiteCopyInstances
public import SingletonTransfer.Regularity.HostHierarchyConstructionAllRanks
public import SingletonTransfer.Regularity.RankCleanedCopyContradiction
public import SingletonTransfer.Regularity.FixedBoundaryCopyBudget
public import SingletonTransfer.Regularity.RankOriginalHostErrorBudget
public import SingletonTransfer.Regularity.RankSourceInstanceTransport

/-!
# Actual quantitative hypergraph removal in every uniformity at least three

The constructed all-rank hierarchy respects the target's prescribed
parts. Original-edge cleaning has an alphabet-independent deletion budget.
A surviving partite copy forces an explicit positive number of original
copies by actual strong counting, contradicting the chosen copy cutoff.
The finite partite-to-ordinary conversion then gives ordinary removal.
All numerical parameters precede the host, and isolated vertices remain.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators
open Regularity Regularity.ComplexPartition Regularity.PartiteComplex
  Regularity.LocalVertices Regularity.VertexRefinement

attribute [local instance] Classical.propDecidable

/-- The actual hierarchy, cleaning and strong-counting construction
proves quantitative partite removal for every positive hierarchy rank. -/
theorem partiteRemoval_rank (r h : ℕ) (F : KGraph (r + 2) (Fin h))
    (hr : 1 ≤ r) (hF : F.edges.Nonempty) : PartiteRemoval F := by
  classical
  have hkh : r + 2 ≤ h := by
    obtain ⟨X, hX⟩ := hF
    have hc := Finset.card_le_univ X
    simpa only [F.uniform X hX, Fintype.card_fin] using hc
  have hh : 0 < h := (by omega : 0 < r + 2).trans_le hkh
  have hhR : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  have hhOne : (1 : ℝ) ≤ h := Nat.one_le_cast.mpr hh
  intro ε hε
  let ζ : ℝ := min (ε / ((((r + 2 : ℕ) : ℝ) + 2) * (h : ℝ) ^ (r + 2)))
    (1 / (4 * (h : ℝ)))
  have hζ : 0 < ζ := lt_min (div_pos hε (by positivity)) (by positivity)
  have hζparent : ζ * h ≤ 1 / 4 := by
    have he := (le_div_iff₀ (by positivity : 0 < 4 * (h : ℝ))).mp
      (min_le_right (ε / ((((r + 2 : ℕ) : ℝ) + 2) * (h : ℝ) ^ (r + 2)))
        (1 / (4 * (h : ℝ))))
    change ζ * (4 * h) ≤ 1 at he
    nlinarith only [he]
  have hζhalf : ζ ≤ 1 / 2 := by
    have hm := mul_le_mul_of_nonneg_left hhOne hζ.le
    nlinarith only [hm, hζparent]
  have hζbudget : (((r + 2 : ℕ) : ℝ) + 2) * ζ * (h : ℝ) ^ (r + 2) ≤ ε := by
    have he := (le_div_iff₀ (by positivity :
      0 < (((r + 2 : ℕ) : ℝ) + 2) * (h : ℝ) ^ (r + 2))).mp (min_le_left
        (ε / ((((r + 2 : ℕ) : ℝ) + 2) * (h : ℝ) ^ (r + 2))) (1 / (4 * (h : ℝ))))
    change ζ * ((((r + 2 : ℕ) : ℝ) + 2) * (h : ℝ) ^ (r + 2)) ≤ ε at he
    nlinarith only [he]
  obtain ⟨parameters⟩ := nonempty_rankCountingParameters.{0, 0} r F hr hζ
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
  let q (a : ℕ → ℕ) (_t : ℕ) := parameters.tests a
  let δ (a : ℕ → ℕ) (_t _j : ℕ) := parameters.lowerError a
  let γ (_a : ℕ → ℕ) (_t : ℕ) := δtop / 2
  obtain ⟨U, hU, hcutoff⟩ :=
    RankHostGeometry.exists_host_rank_source_stabilization_of_construction.{0}
      (hostHierarchyConstruction_allRanks r hr) 2 h h (fun _ => 1) (by decide) hh
      q (fun a _ => parameters.tests_pos a)
      δ (fun a _ _ => parameters.lowerError_pos a)
      γ (fun _ _ => half_pos hδtop) hν hζ
  obtain ⟨N, hN, hhost⟩ := hcutoff (fun a _ => parameters.cutoff a) 1 (by decide)
  let copyBound := originalHostCopyCoefficient F U ζ
  have hcopyBound : 0 < copyBound := originalHostCopyCoefficient_pos F hU hζ
  refine ⟨copyBound / 2, half_pos hcopyBound, N, ?_⟩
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

/-- Quantitative partite removal with actual edge deletions holds for
every finite nonempty-edged target in every uniformity at least three. -/
theorem partiteRemoval {k h : ℕ} (F : KGraph k (Fin h))
    (hk : 3 ≤ k) (hF : F.edges.Nonempty) : PartiteRemoval F := by
  obtain ⟨r, hr, hkr⟩ : ∃ r : ℕ, 1 ≤ r ∧ k = r + 2 := ⟨k - 2, by omega, by omega⟩
  subst k
  exact partiteRemoval_rank r h F hr hF

/-- Full quantitative hypergraph removal for actual injective copies,
with no regularity or removal theorem supplied as a hypothesis. -/
theorem removal {k h : ℕ} (F : KGraph k (Fin h))
    (hk : 3 ≤ k) (hF : F.edges.Nonempty) : Removal F :=
  removal_of_partiteRemoval F (partiteRemoval F hk hF)

end SingletonTransfer.KGraph
