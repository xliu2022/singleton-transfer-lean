module

public import SingletonTransfer.Regularity.HierarchyProfileCoordinateTests
public import SingletonTransfer.Regularity.ProfileSelection
public import SingletonTransfer.Density.CherryLinks

/-!
# Two prescribed pair labels form an actual cherry test

The two labels other than one chosen completion coordinate prescribe
the two edges incident with the corresponding cluster vertex. Ordering
that vertex first identifies their actual domain with the two original
cherry coordinate tests, including empty domains.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Regularity.FacePartition

open LocalVertices ComplexPartition

universe u v w
attribute [local instance] Classical.propDecidable

private theorem cherry_test_covers (j : Fin 3) :
    ∃ U : CherryDensity.tests, j ∈ U.val := by
  fin_cases j
  · exact ⟨CherryDensity.leftTest, by decide⟩
  · exact ⟨CherryDensity.leftTest, by decide⟩
  · exact ⟨CherryDensity.rightTest, by decide⟩

private theorem cherry_erase_mem (j : Fin 3) (hj : j ≠ 0) :
    Finset.univ.erase j ∈ CherryDensity.tests := by
  fin_cases j
  · exact (hj rfl).elim
  · decide
  · decide

variable {I : Type u} [LinearOrder I] {V : I → Type v} [∀ i, Fintype (V i)]
  {Host : Type w} [Fintype Host] [DecidableEq Host]

def completionBoundaryProfiles (P : FacePartition 3 I V) (e : Face 3 I)
    (i : Fin 3) (p : P.Profile e) : Finset (P.Profile e) :=
  Finset.univ.filter fun z => ∀ j, j ≠ i → z j = p j

def completionBoundary (P : FacePartition 3 I V) (e : Face 3 I)
    (i : Fin 3) (p : P.Profile e) : Finset (LocalVertices V e.val) :=
  P.selectProfiles e Finset.univ (P.completionBoundaryProfiles e i p)

@[simp] theorem mem_completionBoundary (P : FacePartition 3 I V) (e : Face 3 I)
    (i : Fin 3) (p : P.Profile e) (x : LocalVertices V e.val) :
    x ∈ P.completionBoundary e i p ↔ ∀ j, j ≠ i → P.profile e x j = p j := by
  simp only [completionBoundary, mem_selectProfiles, completionBoundaryProfiles,
    Finset.mem_filter, Finset.mem_univ, true_and]

def cherryEnum (e : Face 3 I) (i : Fin 3) : Fin 3 ≃ e.val :=
  (Equiv.swap 0 i).trans (e.val.orderIsoOfFin e.property).toEquiv

def localHostEmbedding (embed : Sigma V ↪ Host) (e : Face 3 I) :
    (Σ j : e.val, V j.val) ↪ Host :=
  (Function.Embedding.sigmaMap ⟨Subtype.val, Subtype.val_injective⟩
    (fun _ => Function.Embedding.refl _)).trans embed

def cherryBoundaryTests (P : FacePartition 3 I V) (embed : Sigma V ↪ Host)
    (e : Face 3 I) (i : Fin 3) (p : P.Profile e) :
    TestSystem.Relations CherryDensity.tests Host := fun U =>
  (P.completionBoundary e i p).image fun x => fun j : U.val =>
    encodeProfileAssignment (cherryEnum e i) (localHostEmbedding embed e) x j.val

theorem domain_cherryBoundaryTests (P : FacePartition 3 I V) (embed : Sigma V ↪ Host)
    (e : Face 3 I) (i : Fin 3) (p : P.Profile e) :
    TestSystem.domain CherryDensity.tests (P.cherryBoundaryTests embed e i p) =
      (P.completionBoundary e i p).image
        (encodeProfileAssignment (cherryEnum e i) (localHostEmbedding embed e)) := by
  let enum := cherryEnum e i
  let embedding := localHostEmbedding embed e
  let encode := encodeProfileAssignment enum embedding
  ext y
  rw [TestSystem.mem_domain, Finset.mem_image]
  constructor
  · intro hy
    have hvertex (j : e.val) : ∃ x : V j.val, embedding ⟨j, x⟩ = y (enum.symm j) := by
      obtain ⟨r, rfl⟩ := enum.surjective j
      obtain ⟨U, hU⟩ := cherry_test_covers r
      obtain ⟨x, _hx, hxy⟩ := Finset.mem_image.mp (hy U)
      refine ⟨x (enum r), ?_⟩
      simpa only [Equiv.symm_apply_apply, encodeProfileAssignment] using congrFun hxy ⟨r, hU⟩
    choose x hx using hvertex
    have hencode : encode x = y := by
      funext r
      simpa only [encode, encodeProfileAssignment, Equiv.symm_apply_apply] using hx (enum r)
    refine ⟨x, ?_, hencode⟩
    apply (P.mem_completionBoundary e i p x).mpr
    intro j hji
    let r := Equiv.swap (0 : Fin 3) i j
    have hr : r ≠ 0 := by
      intro h
      have hj : j = i := by
        have := congrArg (Equiv.swap (0 : Fin 3) i) h
        simpa only [r, Equiv.swap_apply_self, Equiv.swap_apply_left] using this
      exact hji hj
    let U : CherryDensity.tests := ⟨Finset.univ.erase r, cherry_erase_mem r hr⟩
    obtain ⟨z, hz, hzy⟩ := Finset.mem_image.mp (hy U)
    have hargs : LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property j) x =
        LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property j) z := by
      funext l
      let l' : e.val := ⟨l.val, KGraph.faceTuple_subset e.val e.property j l.property⟩
      have hlU : enum.symm l' ∈ U.val := by
        apply Finset.mem_erase.mpr
        refine ⟨?_, Finset.mem_univ _⟩
        intro he
        have henum : enum r = (e.val.orderIsoOfFin e.property).toEquiv j := by
          simp only [enum, cherryEnum, r, Equiv.trans_apply, Equiv.swap_apply_self]
        have hval : l.val = e.val.orderEmbOfFin e.property j := by
          have h := congrArg enum he
          rw [Equiv.apply_symm_apply, henum] at h
          exact congrArg Subtype.val h
        have hne : l.val ≠ e.val.orderEmbOfFin e.property j ∧ l.val ∈ e.val := by
          simpa only [KGraph.faceTuple_val, Finset.mem_erase] using l.property
        exact hne.1 hval
      exact encodeProfileAssignment_eq_at_inverse enum embedding x z l'
        ((congrFun hencode (enum.symm l')).trans (congrFun hzy ⟨enum.symm l', hlU⟩).symm)
    change P.label (KGraph.faceTuple e.val e.property j)
      (LocalVertices.restrict (KGraph.faceTuple_subset e.val e.property j) x) = p j
    rw [hargs]
    exact (P.mem_completionBoundary e i p z).mp hz j hji
  · rintro ⟨x, hx, rfl⟩ U
    exact Finset.mem_image.mpr ⟨x, hx, rfl⟩

end SingletonTransfer.Regularity.FacePartition
