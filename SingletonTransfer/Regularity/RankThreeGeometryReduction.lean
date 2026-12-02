module

public import SingletonTransfer.Regularity.RankThreeOriginalHostExtraction
public import SingletonTransfer.Regularity.RankThreeFinalParameters
public import SingletonTransfer.Regularity.RankThreeEmbeddingParameters
public import SingletonTransfer.Regularity.PairHostSourceProgress

/-!
# A final actual pair geometry produces the original-host reduction

This assembles the constructed embedding parameters with a successful
actual source geometry. The original binary source and the induced host
are identified literally through the same composite vertex embedding.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {ι : Type u} [Fintype ι] {C : ι → Type v} [∀ i, Fintype (C i)]
  {X Host : Type} [Fintype X] [DecidableEq X] [Fintype Host] [DecidableEq Host]

omit [Fintype ι] [∀ i, Fintype (C i)] [Fintype X] in
/-- The actual geometry, its scheduled lower regularity and successful
source repair give a dense forbidden-free reduction of the original host. -/
theorem RankThreeEmbeddingParameters.reduce_geometry
    {F : ∀ i, KGraph 3 (C i)} {ζ : ℝ} (parameters : RankThreeEmbeddingParameters F ζ)
    (hζ : 0 < ζ) (hζone : ζ < 1)
    (G : KGraph 3 Host) (ι₀ : X ↪ Host) (S : PairHostGeometry.{0, 0} X)
    {d error η θ ν : ℝ} {m : ℕ}
    (hGfree : KGraph.FreeFamily F G)
    (hGdense : G.TestDense (TestSystem.completeLayer 3) d error)
    (hgood : S.Good (parameters.tests S.alphabet) η (1 / 2))
    (hη : 0 < η) (hηembed : η ≤ parameters.lowerError S.alphabet)
    (hηcount : η ≤ rankTwoFinalCountingError S.alphabet (Fintype.card S.Index) ζ)
    (horder : parameters.cutoff S.alphabet ≤ S.order)
    (hsource : S.SourceSuccess (fun E => OriginalHost.edgeColour G (E.image ι₀))
      (parameters.tests S.alphabet) (parameters.topError / 2) ν)
    (hθ : 0 < θ)
    (hperturb : parameters.topError / 2 + θ + θ / parameters.topError ≤ parameters.topError)
    (hdτ : ζ ≤ d) (hm : 3 ≤ m) (hmI : m ≤ Fintype.card S.Index)
    (hclean : (m.choose 3 : ℝ) * (ν / θ) < ζ)
    (herror : error * (Fintype.card Host : ℝ) ^ 3 ≤ ζ * (S.order : ℝ) ^ 3) :
    ∃ R : ReducedGraph 3 (Fin m),
      R.UniformDense ((d - ζ - ζ - ζ) / (1 + ζ)) ∧ ReducedGraph.FreeFamily F R := by
  let : ∀ i, Nonempty (S.Vertex i) := fun i =>
    Fintype.card_pos_iff.mp (by rw [S.class_card i]; exact S.order_pos)
  let embed : Sigma S.Vertex ↪ Host := S.embedding.trans ι₀
  let Gs : KGraph 3 (Sigma S.Vertex) := G.clone embed
  let f := S.tripleSource (fun E => OriginalHost.edgeColour G (E.image ι₀))
  have hf (e : Face 3 S.Index) : f e = fun x =>
      OriginalHost.edgeColour G ((toEdge x).image embed) := by
    funext x
    change OriginalHost.edgeColour G (((toEdge x).image S.embedding).image ι₀) = _
    rw [Finset.image_image]
    rfl
  have hbalance := balancedProfiles_rankTwo_of_final_error S.alphabet_pos S.hierarchy
    (parameters.tests_pos _) hη.le hζ hζone hgood.1 hηcount
  have hreg : RegularCells S.hierarchy (fun _ => 1)
      (fun _ => parameters.lowerError S.alphabet) :=
    (hgood.1.one_test (parameters.tests_pos _)).mono_error (fun _ _ => hηembed)
  have hGsfree : KGraph.FreeFamily F Gs := fun i =>
    (hGfree i).precomp (G.cloneEmbedding embed embed.injective)
  have hAfree := parameters.free S.alphabet S.order S.alphabet_pos horder
    S.Index S.Vertex S.class_card S.hierarchy
    (hbalance.topLabel_surjective hζone) Gs hreg hGsfree
  have hs : RankThreeSourceSuccess S.hierarchy f (parameters.tests S.alphabet)
      (parameters.topError / 2) ν S.order := hsource
  have hapos : 0 < rankTwoAlphabet S.alphabet 2 := by
    simpa only [rankTwoAlphabet_two] using S.alphabet_pos
  exact exists_rankThree_reduced_of_original_source
    F G embed S.hierarchy (rankTwoAlphabet_one S.alphabet) hapos f hf hGdense hs
    hbalance hζ.le hζone S.order_pos S.class_card
    (half_le_self parameters.topError_pos.le) parameters.topError_pos hθ hperturb
    hζ.le hdτ hm hmI hclean herror hAfree

end SingletonTransfer.Regularity.ComplexPartition
