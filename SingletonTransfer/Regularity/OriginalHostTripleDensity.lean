module

public import SingletonTransfer.Density.Test
public import SingletonTransfer.Regularity.PolyadClique
public import SingletonTransfer.Regularity.RankThreeReducedFamily
public import SingletonTransfer.Hypergraph.Blowup

/-!
# Original-host density on actual crossing triple classes

Singleton coordinate tests express three prescribed actual vertex classes.
Their ordered domain is in bijection with the actual crossing assignments,
so the host test-density inequality transfers with its original absolute
error. A binary source records precisely the original edges, and cloning
along the actual vertex embedding identifies it with the retained host.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity

open PartiteComplex LocalVertices FacePartition

universe u v w

attribute [local instance] Classical.propDecidable

namespace LocalVertices

variable {I : Type u} [LinearOrder I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]

/-- The actual singleton coordinate tests give density on any three
embedded classes, with the error still measured in the original host. -/
theorem originalHost_triple_count (G : KGraph 3 Host) {d η : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer 3) d η)
    (ι : Sigma V ↪ Host) (e : Face 3 I) :
    d * (Fintype.card (LocalVertices V e.val) : ℝ) -
        η * (Fintype.card Host : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun x : LocalVertices V e.val =>
        (toEdge x).image ι ∈ G.edges).card : ℝ) := by
  let enum : Fin 3 ≃ e.val := (e.val.orderIsoOfFin e.property).toEquiv
  let encode (x : LocalVertices V e.val) (i : Fin 3) : Host :=
    ι ⟨(enum i).val, x (enum i)⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    funext i
    obtain ⟨j, rfl⟩ := enum.surjective i
    have heq := ι.injective (congrFun hxy j)
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  let Q : TestSystem.Relations (TestSystem.completeLayer 3) Host := fun U =>
    Finset.univ.filter fun x => ∀ i : U.val,
      ∃ y : V (enum i.val).val, ι ⟨(enum i.val).val, y⟩ = x i
  have hmem (x : Fin 3 → Host) :
      x ∈ TestSystem.domain (TestSystem.completeLayer 3) Q ↔
        ∀ i : Fin 3, ∃ y : V (enum i).val, ι ⟨(enum i).val, y⟩ = x i := by
    rw [TestSystem.mem_domain]
    constructor
    · intro hx i
      let U : TestSystem.completeLayer 3 := ⟨{i}, by
        simp only [TestSystem.mem_completeLayer, Finset.card_singleton]⟩
      exact (Finset.mem_filter.mp (hx U)).2 ⟨i, Finset.mem_singleton_self i⟩
    · intro hx U
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => hx i.val⟩
  have hdomain : TestSystem.domain (TestSystem.completeLayer 3) Q =
      (Finset.univ : Finset (LocalVertices V e.val)).image encode := by
    ext x
    rw [hmem, Finset.mem_image]
    constructor
    · intro hx
      have hy (i : e.val) : ∃ y : V i.val, ι ⟨i.val, y⟩ = x (enum.symm i) := by
        obtain ⟨j, rfl⟩ := enum.surjective i
        simpa only [Equiv.symm_apply_apply] using hx j
      choose y hy using hy
      refine ⟨y, Finset.mem_univ _, ?_⟩
      funext i
      simpa only [encode, Equiv.symm_apply_apply] using hy (enum i)
    · rintro ⟨y, _, rfl⟩ i
      exact ⟨y (enum i), rfl⟩
  have hedge (x : LocalVertices V e.val) :
      KGraph.tupleEdge (encode x) = (toEdge x).image ι := by
    ext z
    simp only [KGraph.mem_tupleEdge, toEdge, Finset.mem_image, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, rfl⟩
      exact ⟨⟨(enum i).val, x (enum i)⟩, ⟨enum i, rfl⟩, rfl⟩
    · rintro ⟨y, ⟨i, rfl⟩, rfl⟩
      obtain ⟨j, rfl⟩ := enum.surjective i
      exact ⟨j, rfl⟩
  have hcard : (TestSystem.domain (TestSystem.completeLayer 3) Q).card =
      Fintype.card (LocalVertices V e.val) := by
    rw [hdomain, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  have hcount : TestSystem.edgeCount G (TestSystem.completeLayer 3) Q =
      (Finset.univ.filter fun x : LocalVertices V e.val => (toEdge x).image ι ∈ G.edges).card := by
    rw [TestSystem.edgeCount, hdomain, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    congr 1
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, KGraph.mem_toPalette, hedge]
  simpa only [hcard, hcount] using hG Q

/-- Equal actual cluster orders turn the preceding exact domain count
into the cubic scale used by original-source reduced extraction. -/
theorem originalHost_triple_count_of_equal_classes (G : KGraph 3 Host) {d η : ℝ}
    (hG : G.TestDense (TestSystem.completeLayer 3) d η)
    (ι : Sigma V ↪ Host) {n : ℕ} (hsize : ∀ i, Fintype.card (V i) = n)
    (e : Face 3 I) :
    d * (n : ℝ) ^ 3 - η * (Fintype.card Host : ℝ) ^ 3 ≤
      ((Finset.univ.filter fun x : LocalVertices V e.val =>
        (toEdge x).image ι ∈ G.edges).card : ℝ) := by
  simpa only [LocalVertices.card_eq_pow hsize, e.property, Nat.cast_pow] using
    originalHost_triple_count G hG ι e

end LocalVertices

namespace OriginalHost

variable {Host : Type u} [DecidableEq Host]

/-- One precisely when the unordered set is an original host edge. -/
def edgeColour {k : ℕ} (G : KGraph k Host) (E : Finset Host) : Fin 2 :=
  if E ∈ G.edges then 1 else 0

@[simp] theorem edgeColour_eq_one {k : ℕ} (G : KGraph k Host) (E : Finset Host) :
    edgeColour G E = 1 ↔ E ∈ G.edges := by
  by_cases h : E ∈ G.edges <;> simp [edgeColour, h]

variable {I : Type v} [Fintype I] [LinearOrder I] {V : I → Type w} [∀ i, Fintype (V i)]
  [DecidableEq (Sigma V)]

omit [LinearOrder I] [DecidableEq (Sigma V)] in
/-- On actual crossing triples, the binary original source is exactly
the host relation of the induced clone on the retained vertices. -/
theorem labelCell_edgeColour (G : KGraph 3 Host) (ι : Sigma V ↪ Host) (e : Face 3 I) :
    labelCell (fun x : LocalVertices V e.val => edgeColour G ((toEdge x).image ι)) 1 =
      hostRelation (G.clone ι) e.val := by
  ext x
  simp only [mem_labelCell, edgeColour_eq_one, mem_hostRelation, KGraph.mem_clone,
    card_toEdge, e.property, true_and]

end OriginalHost
end SingletonTransfer.Regularity
