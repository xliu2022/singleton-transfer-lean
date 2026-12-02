module

public import SingletonTransfer.Regularity.OriginalHostTripleDensity
public import SingletonTransfer.Regularity.ProfileSelection
public import SingletonTransfer.Density.VertexPair

/-!
# Original-host vertex–pair tests on actual cluster cells

An actual assignment domain closed under changing one cluster coordinate is
a vertex–pair rectangle after ordering that cluster first. Its density bound
therefore keeps exactly the original host's absolute error. In particular,
any union of labels on the opposite pair is a valid test, regardless of how
many labels it contains.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.LocalVertices

open TestSystem FacePartition

universe u v w
variable {I : Type u} [LinearOrder I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]

attribute [local instance] Classical.propDecidable

omit [LinearOrder I] in
/-- A domain with one genuinely free vertex coordinate is one actual
vertex–pair test in the original host. -/
theorem originalHost_free_coordinate_count (G : KGraph 3 Host) {d η : ℝ}
    (hG : G.TestDense VertexPairDensity.tests d η)
    (ι : Sigma V ↪ Host) (e : Face 3 I) (enum : Fin 3 ≃ e.val)
    (Ω : Finset (LocalVertices V e.val))
    (hΩ : ∀ x ∈ Ω, ∀ v : V (enum 0).val,
      Function.update x (enum 0) v ∈ Ω) :
    d * (Ω.card : ℝ) - η * (Fintype.card Host : ℝ) ^ 3 ≤
      ((Ω.filter fun x => (toEdge x).image ι ∈ G.edges).card : ℝ) := by
  let encode (x : LocalVertices V e.val) (i : Fin 3) : Host :=
    ι ⟨(enum i).val, x (enum i)⟩
  have hinj : Function.Injective encode := by
    intro x y hxy
    funext i
    obtain ⟨j, rfl⟩ := enum.surjective i
    have heq := ι.injective (congrFun hxy j)
    exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
  let A : Finset Host := Finset.univ.image (fun v : V (enum 0).val => ι ⟨_, v⟩)
  let B : Finset (OtherPositions (0 : Fin 3) → Host) :=
    Ω.image fun x i => encode x i.val
  have hdomain : cylinder (0 : Fin 3) B A = Ω.image encode := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxA, hxB⟩ := mem_cylinder.mp hx
      obtain ⟨v, _, hv⟩ := Finset.mem_image.mp hxA
      obtain ⟨y, hy, hey⟩ := Finset.mem_image.mp hxB
      refine Finset.mem_image.mpr ⟨Function.update y (enum 0) v, hΩ y hy v, ?_⟩
      funext j
      by_cases hj : j = 0
      · subst j
        simpa only [encode, Function.update_self] using hv
      · have hji : enum j ≠ enum 0 := fun he => hj (enum.injective he)
        simpa only [encode, Function.update_of_ne hji] using congrFun hey ⟨j, hj⟩
    · rintro hx
      obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
      apply mem_cylinder.mpr
      refine ⟨?_, Finset.mem_image.mpr ⟨y, hy, rfl⟩⟩
      exact Finset.mem_image.mpr ⟨y (enum 0), Finset.mem_univ _, rfl⟩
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
  have hcard : (domain (splitCoordinate (0 : Fin 3))
      (splitRelations 0 A B)).card = Ω.card := by
    rw [domain_splitRelations, hdomain, Finset.card_image_of_injective _ hinj]
  have hcount : edgeCount G (splitCoordinate (0 : Fin 3)) (splitRelations 0 A B) =
      (Ω.filter fun x => (toEdge x).image ι ∈ G.edges).card := by
    rw [edgeCount, domain_splitRelations, hdomain, Finset.filter_image,
      Finset.card_image_of_injective _ hinj]
    congr 1
    ext x
    simp only [Finset.mem_filter, KGraph.mem_toPalette, hedge]
  simpa only [VertexPairDensity.tests, hcard, hcount] using hG (splitRelations 0 A B)

/-- Simultaneously test any chosen union of labels on one opposite pair.
No factor involving the number of labels enters the absolute error. -/
theorem originalHost_pairLabel_union_count (G : KGraph 3 Host) {d η : ℝ}
    (hG : G.TestDense VertexPairDensity.tests d η)
    (ι : Sigma V ↪ Host) (P : FacePartition 3 I V) (e : Face 3 I)
    (i : Fin 3) (B : Finset (Fin (P.size (KGraph.faceTuple e.val e.property i)))) :
    let Ω := P.selectProfiles e Finset.univ (Finset.univ.filter fun p => p i ∈ B)
    d * (Ω.card : ℝ) - η * (Fintype.card Host : ℝ) ^ 3 ≤
      ((Ω.filter fun x => (toEdge x).image ι ∈ G.edges).card : ℝ) := by
  let enum : Fin 3 ≃ e.val :=
    (Equiv.swap 0 i).trans (e.val.orderIsoOfFin e.property).toEquiv
  apply originalHost_free_coordinate_count G hG ι e enum
  intro x hx v
  simp only [mem_selectProfiles, Finset.mem_univ, true_and, Finset.mem_filter] at hx ⊢
  have hprofile : P.profile e (Function.update x (enum 0) v) i = P.profile e x i := by
    apply congrArg (P.label (KGraph.faceTuple e.val e.property i))
    funext j
    apply Function.update_of_ne
    intro he
    have hval := congrArg Subtype.val he
    have hj : j.val ≠ e.val.orderEmbOfFin e.property i ∧ j.val ∈ e.val := by
      simpa only [KGraph.faceTuple_val, Finset.mem_erase] using j.property
    apply hj.1
    simp only [enum, Equiv.trans_apply, Equiv.swap_apply_left] at hval
    exact hval
  rwa [hprofile]

end SingletonTransfer.Regularity.LocalVertices
