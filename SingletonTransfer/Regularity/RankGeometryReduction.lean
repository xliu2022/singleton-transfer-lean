module

public import SingletonTransfer.Regularity.RankOriginalHostExtraction
public import SingletonTransfer.Regularity.RankFinalParameters
public import SingletonTransfer.Regularity.RankHostGeometrySourceAlternative

/-!
# Actual successful all-rank geometry reduces the original host

The fixed top embedding error precedes every lower alphabet. The actual
scheduled hierarchy then gives both sharp profile balance and all lower
embedding hypotheses. Its successful source is literally the binary edge
source of the supplied original host, so the resulting reduced exclusion
and density apply to that same host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v w z

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
  {Host : Type z} [Fintype Host] [DecidableEq Host]

omit [Fintype ι] [∀ i, Fintype (C i)] in
/-- Actual regularity, source success and original coordinate-test
density give a dense forbidden-free reduced graph in every rank. -/
theorem RankEmbeddingParameters.reduce_geometry
    {r : ℕ} {F : ∀ i, KGraph (r + 2) (C i)} {ζ : ℝ}
    (parameters : RankEmbeddingParameters.{u, v, w} r F ζ)
    (hr : 1 ≤ r) (hζ : 0 < ζ) (hζone : ζ < 1)
    (G : KGraph (r + 2) Host) (S : RankHostGeometry.{w, z} r Host)
    {d error θ ν : ℝ} {m : ℕ}
    (hGfree : KGraph.FreeFamily F G)
    (hGdense : G.TestDense (TestSystem.completeLayer (r + 2)) d error)
    (hgood : S.Good (parameters.testSchedule S.alphabet (Fintype.card S.Index))
      (parameters.errorSchedule ζ S.alphabet (Fintype.card S.Index)) (1 / 2))
    (horder : parameters.cutoffSchedule S.alphabet (Fintype.card S.Index) ≤ S.order)
    (hsource : S.SourceSuccess (OriginalHost.edgeColour G)
      (parameters.testSchedule S.alphabet (Fintype.card S.Index))
      (parameters.topError / 2) ν)
    (hθ : 0 < θ)
    (hperturb : parameters.topError / 2 + θ + θ / parameters.topError ≤ parameters.topError)
    (hdτ : ζ ≤ d) (hm : r + 2 ≤ m) (hmI : m ≤ Fintype.card S.Index)
    (hclean : (m.choose (r + 2) : ℝ) * (ν / (θ * (1 - ζ))) < ζ)
    (herror : error * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      ζ * topCellVolume r S.alphabet S.order) :
    ∃ R : ReducedGraph (r + 2) (Fin m),
      R.UniformDense (((d - ζ) * (1 - ζ) - ζ - ζ * (1 + ζ)) / (1 + ζ)) ∧
        ReducedGraph.FreeFamily F R := by
  let : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  let Gs : KGraph (r + 2) (Sigma S.Vertex) := G.clone S.embedding
  let f := S.rankSource (OriginalHost.edgeColour G)
  have hf (e : Face (r + 2) S.Index) :
      f e = fun x => OriginalHost.edgeColour G ((toEdge x).image S.embedding) := rfl
  have ha : ∀ j ∈ Finset.Icc 1 (r + 1), 0 < S.alphabet j :=
    fun j _ => S.alphabet_pos_all j
  have hbalance := parameters.good_balance S hζ hζone hgood
  have hGsfree : KGraph.FreeFamily F Gs := fun i =>
    (hGfree i).precomp (G.cloneEmbedding S.embedding S.embedding.injective)
  have hAfree := fun p haTop => parameters.free_of_geometry S hgood horder
    (hbalance.topLabel_surjective hζone) Gs hGsfree p haTop
  have hunit : (1 : ℝ) ≤ (S.alphabet (r + 1) : ℝ) ^ (r + 2) :=
    one_le_pow₀ (by exact_mod_cast S.alphabet_pos_all (r + 1))
  have hbase : 0 ≤ ζ * topCellVolume r S.alphabet S.order :=
    mul_nonneg hζ.le (topCellVolume_pos r S.alphabet S.order_pos ha).le
  have herror' : error * (Fintype.card Host : ℝ) ^ (r + 2) ≤
      ζ * topCellVolume r S.alphabet S.order * (S.alphabet (r + 1) : ℝ) ^ (r + 2) :=
    herror.trans (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hunit hbase)
  exact exists_rank_reduced_of_original_source hr F G S.embedding S.hierarchy ha f hf
    hGdense hsource hbalance hζ.le hζone S.order_pos S.class_card
    (half_le_self parameters.topError_pos.le) parameters.topError_pos hθ hperturb
    hζ.le hdτ hm hmI hclean herror' (fun p => hAfree p _)

end SingletonTransfer.Regularity.ComplexPartition
