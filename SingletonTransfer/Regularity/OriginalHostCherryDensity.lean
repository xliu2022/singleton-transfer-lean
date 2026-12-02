module

public import SingletonTransfer.Regularity.CherryProfileCoordinateTests
public import SingletonTransfer.Regularity.OriginalHostTripleDensity

/-! Original cherry density on two actual pair-label cells, with the original absolute error. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.LocalVertices

open FacePartition ComplexPartition

universe u v w
attribute [local instance] Classical.propDecidable
variable {I : Type u} [LinearOrder I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]

theorem originalHost_cherryLabel_count (G : KGraph 3 Host) {d η : ℝ}
    (hG : G.TestDense CherryDensity.tests d η) (embed : Sigma V ↪ Host)
    (P : FacePartition 3 I V) (e : Face 3 I) (i : Fin 3) (p : P.Profile e) :
    d * ((P.completionBoundary e i p).card : ℝ) - η * (Fintype.card Host : ℝ) ^ 3 ≤
      (((P.completionBoundary e i p).filter fun x => (toEdge x).image embed ∈ G.edges).card : ℝ) := by
  let enum := cherryEnum e i
  let embedding := localHostEmbedding embed e
  let encode := encodeProfileAssignment enum embedding
  let Q := P.cherryBoundaryTests embed e i p
  have hinj : Function.Injective encode := encodeProfileAssignment_injective enum embedding
  have hdomain : TestSystem.domain CherryDensity.tests Q =
      (P.completionBoundary e i p).image encode := P.domain_cherryBoundaryTests embed e i p
  have hedge (x : LocalVertices V e.val) :
      KGraph.tupleEdge (encode x) = (toEdge x).image embed := by
    ext z
    simp only [KGraph.mem_tupleEdge, toEdge, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨(enum j).val, x (enum j)⟩, ⟨enum j, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨j, rfl⟩, rfl⟩
      obtain ⟨r, rfl⟩ := enum.surjective j
      exact ⟨r, rfl⟩
  have hcard : (TestSystem.domain CherryDensity.tests Q).card =
      (P.completionBoundary e i p).card := by
    rw [hdomain, Finset.card_image_of_injective _ hinj]
  have hcount : TestSystem.edgeCount G CherryDensity.tests Q =
      ((P.completionBoundary e i p).filter fun x => (toEdge x).image embed ∈ G.edges).card := by
    rw [TestSystem.edgeCount, hdomain, Finset.filter_image, Finset.card_image_of_injective _ hinj]
    congr 1
    ext x
    simp only [Finset.mem_filter, KGraph.mem_toPalette, hedge]
  simpa only [hcard, hcount] using hG Q

end SingletonTransfer.Regularity.LocalVertices
