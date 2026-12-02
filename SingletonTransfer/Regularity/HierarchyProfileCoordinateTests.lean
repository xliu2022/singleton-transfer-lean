module

public import SingletonTransfer.Regularity.ComplexPartition
public import SingletonTransfer.Hypergraph.TestSystem

/-!
# Complete hierarchy profiles are actual coordinate-test domains

A rank `k-2` profile on `k` clusters is specified by coordinate tests on
all `(k-2)`-sets of positions. The test on a position set is the actual
projection of that profile's fibre. Every lower face is covered by such
a position set, so satisfying all projections reconstructs the complete
profile. Empty fibres and all lower labels are included in the identity.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open PartiteComplex LocalVertices

universe u v w

attribute [local instance] Classical.propDecidable

private theorem exists_completeLayer_superset {k : ℕ} (Z : Finset (Fin k))
    (hZ : Z.card ≤ k - 2) :
    ∃ U : TestSystem.completeLayer k, Z ⊆ U.val := by
  obtain ⟨U, hZU, _hU, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ Z) hZ (by simp only [Finset.card_univ, Fintype.card_fin]; omega)
  exact ⟨⟨U, TestSystem.mem_completeLayer.mpr hcard⟩, hZU⟩

variable {I : Type u} [Fintype I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [DecidableEq Host] {k : ℕ} {a : ℕ → ℕ}

/-- Order the actual selected cluster vertices in the original host. -/
def encodeProfileAssignment (enum : Fin k ≃ I) (embed : Sigma V ↪ Host)
    (x : ∀ i, V i) (j : Fin k) : Host := embed ⟨enum j, x (enum j)⟩

omit [Fintype I] [∀ i, Fintype (V i)] [DecidableEq Host] in
/-- Equality at one position recovers that actual cluster vertex. -/
theorem encodeProfileAssignment_eq_at_inverse
    (enum : Fin k ≃ I) (embed : Sigma V ↪ Host) (x y : ∀ i, V i) (i : I)
    (h : encodeProfileAssignment enum embed x (enum.symm i) =
      encodeProfileAssignment enum embed y (enum.symm i)) : x i = y i := by
  obtain ⟨j, rfl⟩ := enum.surjective i
  have hx := congrArg (encodeProfileAssignment enum embed x) (enum.symm_apply_apply j)
  have hy := congrArg (encodeProfileAssignment enum embed y) (enum.symm_apply_apply j)
  exact eq_of_heq (Sigma.mk.inj_iff.mp (embed.injective (hx.symm.trans (h.trans hy)))).2

omit [Fintype I] [∀ i, Fintype (V i)] [DecidableEq Host] in
theorem encodeProfileAssignment_injective
    (enum : Fin k ≃ I) (embed : Sigma V ↪ Host) :
    Function.Injective (encodeProfileAssignment enum embed) := by
  intro x y h
  funext i
  exact encodeProfileAssignment_eq_at_inverse enum embed x y i (congrFun h _)

/-- Each coordinate test is an actual projection of the complete fibre. -/
def profileCoordinateTests (enum : Fin k ≃ I) (embed : Sigma V ↪ Host)
    (P : Labeling V (k - 2) a) (p : Profile I (k - 2) a) :
    TestSystem.Relations (TestSystem.completeLayer k) Host := fun U =>
  (fiber P p).image (fun x => fun j : U.val => encodeProfileAssignment enum embed x j.val)

variable [Fintype Host]

/-- The ordered coordinate-test domain is exactly the actual profile
fibre, injected into the original host. -/
theorem domain_profileCoordinateTests (hk : 3 ≤ k)
    (enum : Fin k ≃ I) (embed : Sigma V ↪ Host)
    (P : Labeling V (k - 2) a) (p : Profile I (k - 2) a) :
    TestSystem.domain (TestSystem.completeLayer k) (profileCoordinateTests enum embed P p) =
      (fiber P p).image (encodeProfileAssignment enum embed) := by
  ext y
  rw [TestSystem.mem_domain, Finset.mem_image]
  constructor
  · intro hy
    have hvertex (i : I) : ∃ x : V i, embed ⟨i, x⟩ = y (enum.symm i) := by
      obtain ⟨j, rfl⟩ := enum.surjective i
      obtain ⟨U, hU⟩ := exists_completeLayer_superset ({j} : Finset (Fin k))
        (by rw [Finset.card_singleton]; omega)
      obtain ⟨x, _hx, hxy⟩ := Finset.mem_image.mp (hy U)
      have hjU : j ∈ U.val := hU (Finset.mem_singleton_self j)
      refine ⟨x (enum j), ?_⟩
      simpa only [Equiv.symm_apply_apply, encodeProfileAssignment] using
        congrFun hxy ⟨j, hjU⟩
    choose x hx using hvertex
    have hencode : encodeProfileAssignment enum embed x = y := by
      funext j
      simpa only [encodeProfileAssignment, Equiv.symm_apply_apply] using hx (enum j)
    refine ⟨x, ?_, hencode⟩
    apply (mem_fiber P p x).mpr
    funext Y
    obtain ⟨U, hYU⟩ := exists_completeLayer_superset (Y.val.map enum.symm.toEmbedding)
      (by rw [Finset.card_map]; exact ((mem_completeFaces (k - 2) Y.val).mp Y.property).2)
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hy U)
    have hargs : LocalVertices.globalRestrict x Y.val = LocalVertices.globalRestrict z Y.val := by
      funext i
      apply encodeProfileAssignment_eq_at_inverse enum embed x z i.val
      have hiU : enum.symm i.val ∈ U.val := hYU
        (Finset.mem_map.mpr ⟨i.val, i.property, rfl⟩)
      exact (congrFun hencode (enum.symm i.val)).trans
        (congrFun hzy ⟨enum.symm i.val, hiU⟩).symm
    change P.label Y (LocalVertices.globalRestrict x Y.val) = p Y
    rw [hargs]
    exact congrFun ((mem_fiber P p z).mp hz) Y
  · rintro ⟨x, hx, rfl⟩ U
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

end SingletonTransfer.Regularity.ComplexPartition
