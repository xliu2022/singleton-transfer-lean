module

public import SingletonTransfer.Regularity.HierarchyProfileCoordinateTests
public import SingletonTransfer.Regularity.OriginalHostTripleDensity
public import SingletonTransfer.Regularity.BalancedProfileMarginals

/-!
# Original-host density inside an actual lower hierarchy profile

The complete `(k-2)` coordinate test domain is exactly the actual selected
lower-profile relation, even when its fibre is empty. Its ordered tuples
are in bijection with the original crossing assignments. Thus the original
host density inequality has its original absolute error and no additional
counting loss. Binary source colour one is precisely the induced original
host relation restricted to this same lower boundary.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex LocalVertices FacePartition ComplexPartition

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {Host : Type w} [Fintype Host] [DecidableEq Host]
  {k : ℕ} {a : ℕ → ℕ}

/-- The original host's complete coordinate-test density applies to every
actual rank `k-2` profile boundary, with its unchanged ambient error. -/
theorem originalHost_profile_count (hk : 3 ≤ k) (G : KGraph k Host) {d error : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer k) d error)
    (embed : Sigma V ↪ Host) (P : Labeling V (k - 2) a)
    (p : Profile I (k - 2) a) (e : Face k I) :
    d * ((relation P p e.val).card : ℝ) - error * (Fintype.card Host : ℝ) ^ k ≤
      (((relation P p e.val).filter fun x => (toEdge x).image embed ∈ G.edges).card : ℝ) := by
  let enum : Fin k ≃ e.val := (e.val.orderIsoOfFin e.property).toEquiv
  let incl : (Σ i : e.val, V i.val) ↪ Sigma V :=
    Function.Embedding.sigmaMap ⟨Subtype.val, Subtype.val_injective⟩
      (fun _ => Function.Embedding.refl _)
  let localEmbed := incl.trans embed
  let encode := encodeProfileAssignment enum localEmbed
  let Q := profileCoordinateTests enum localEmbed (P.restrict e.val) (restrictProfile p e.val)
  have hinj : Function.Injective encode := encodeProfileAssignment_injective enum localEmbed
  have hdomain : TestSystem.domain (TestSystem.completeLayer k) Q =
      (relation P p e.val).image encode := by
    have h := domain_profileCoordinateTests hk enum localEmbed (P.restrict e.val)
      (restrictProfile p e.val)
    rw [fiber_restrict_eq_relation] at h
    exact h
  have hedge (x : LocalVertices V e.val) :
      KGraph.tupleEdge (encode x) = (toEdge x).image embed := by
    ext z
    simp only [KGraph.mem_tupleEdge, toEdge, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨⟨(enum j).val, x (enum j)⟩, ⟨enum j, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, rfl⟩ := enum.surjective i
      exact ⟨j, rfl⟩
  have hcard : (TestSystem.domain (TestSystem.completeLayer k) Q).card =
      (relation P p e.val).card := by
    rw [hdomain, Finset.card_image_of_injective _ hinj]
  have hcount : TestSystem.edgeCount G (TestSystem.completeLayer k) Q =
      ((relation P p e.val).filter fun x => (toEdge x).image embed ∈ G.edges).card := by
    rw [TestSystem.edgeCount, hdomain, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    congr 1
    ext x
    simp only [Finset.mem_filter, KGraph.mem_toPalette, hedge]
  simpa only [hcard, hcount] using hG Q

/-- The same original-host bound written on the induced host relation
inside the chosen lower-profile boundary. -/
theorem originalHost_profile_count_inter (hk : 3 ≤ k) (G : KGraph k Host) {d error : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer k) d error)
    (embed : Sigma V ↪ Host) (P : Labeling V (k - 2) a)
    (p : Profile I (k - 2) a) (e : Face k I) :
    d * ((relation P p e.val).card : ℝ) - error * (Fintype.card Host : ℝ) ^ k ≤
      ((relation P p e.val ∩ hostRelation (G.clone embed) e.val).card : ℝ) := by
  have h := originalHost_profile_count hk G hG embed P p e
  convert h using 1
  congr 2
  ext x
  simp only [Finset.mem_inter, Finset.mem_filter, mem_hostRelation,
    KGraph.mem_clone, card_toEdge, e.property, true_and]

end LocalVertices

namespace OriginalHost

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [DecidableEq Host] {k : ℕ}

/-- Colour one of the original source restricted to any actual crossing
boundary is exactly the original induced host relation on that boundary. -/
theorem filter_edgeColour (G : KGraph k Host) (embed : Sigma V ↪ Host)
    (e : Face k I) (Ω : Finset (LocalVertices V e.val)) :
    Ω.filter (fun x => edgeColour G ((toEdge x).image embed) = 1) =
      Ω ∩ hostRelation (G.clone embed) e.val := by
  ext x
  simp only [Finset.mem_filter, edgeColour_eq_one, Finset.mem_inter,
    mem_hostRelation, KGraph.mem_clone, card_toEdge, e.property, true_and]

end OriginalHost
end SingletonTransfer.Regularity
