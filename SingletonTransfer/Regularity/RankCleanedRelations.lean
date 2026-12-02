module

public import SingletonTransfer.Regularity.ActualCellCleaning
public import SingletonTransfer.Regularity.RankOriginalSourceRegularity
public import SingletonTransfer.Regularity.RankReducedIrregularMass
public import SingletonTransfer.Regularity.PartiteClique

/-!
# Actual original-edge cleaning at all ranks

On every crossing face, delete original edges in irregular full-profile
cells and in cells of density at most the cutoff. Source success controls
the total irregular assignment cost without any alphabet factor. Every
surviving actual assignment gives a selected fixed-boundary reduced tuple.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

open scoped BigOperators
open PartiteComplex LocalVertices FacePartition

universe u v

attribute [local instance] Classical.propDecidable

variable {I : Type u} [Fintype I] [LinearOrder I] {V : I → Type v}
  [∀ i, Fintype (V i)] {a : ℕ → ℕ} {k c q n : ℕ}

/-- Retain the original host assignments in regular dense full-profile cells. -/
def Labeling.cleanedHostRelations (P : Labeling V (k - 1) a)
    (G : KGraph k (Sigma V)) (q : ℕ) (ε τ : ℝ) (e : Face k I) :
    Finset (LocalVertices V e.val) :=
  cleanCellAssignments (ofAssignment (P.restrict e.val)) (hostRelation G e.val)
    (FaceTest q e) ε τ

/-- Every cleaned relation is still an original host relation. -/
theorem Labeling.cleanedHostRelations_subset (P : Labeling V (k - 1) a)
    (G : KGraph k (Sigma V)) (q : ℕ) (ε τ : ℝ) (e : Face k I) :
    P.cleanedHostRelations G q ε τ e ⊆ hostRelation G e.val :=
  cleanCellAssignments_subset _ _ _ _ _

variable [∀ i, Nonempty (V i)]

/-- The total cost of the actual original-edge cleaning is independent
of all lower alphabets. Every deleted assignment is charged once. -/
theorem RankSourceSuccess.total_cleanedHost_loss_le
    (P : Labeling V (k - 1) a)
    (f : ∀ e : Face k I, LocalVertices V e.val → Fin c) (j : Fin c)
    (G : KGraph k (Sigma V))
    (hf : ∀ e, labelCell (f e) j = hostRelation G e.val)
    {γ ν ε θ τ : ℝ} (hs : RankSourceSuccess P f q γ ν n)
    (hsize : ∀ i, Fintype.card (V i) = n)
    (hγε : γ ≤ ε) (hε : 0 < ε) (hθ : 0 < θ)
    (hbudget : γ + θ + θ / ε ≤ ε) (hτ : 0 ≤ τ) :
    (∑ e : Face k I,
      ((hostRelation G e.val \ P.cleanedHostRelations G q ε τ e).card : ℝ)) ≤
      (τ + ν / θ) * Fintype.card (Face k I) * (n : ℝ) ^ k := by
  have hface (e : Face k I) :
      ((hostRelation G e.val \ P.cleanedHostRelations G q ε τ e).card : ℝ) ≤
        τ * (n : ℝ) ^ k +
          (irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
            (FaceTest q e) ε).card := by
    have hclean := card_removed_cleanCellAssignments_le
      (ofAssignment (P.restrict e.val)) (hostRelation G e.val) (FaceTest q e) ε hτ
    have hcard : (Fintype.card (LocalVertices V e.val) : ℝ) = (n : ℝ) ^ k := by
      rw [LocalVertices.card_eq_pow hsize, e.property, Nat.cast_pow]
    have hsub : irregularAssignments (ofAssignment (P.restrict e.val))
        (hostRelation G e.val) (FaceTest q e) ε ⊆
          irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
            (FaceTest q e) ε := by
      intro x hx
      apply Finset.mem_biUnion.mpr
      exact ⟨j, Finset.mem_univ _, by simpa only [hf] using hx⟩
    rw [hcard] at hclean
    exact hclean.trans (add_le_add le_rfl (Nat.cast_le.mpr (Finset.card_le_card hsub)))
  have hsum := Finset.sum_le_sum (fun e (_ : e ∈ (Finset.univ : Finset (Face k I))) => hface e)
  have hbad := hs.total_original_irregularColourAssignments_le P f hγε hε hθ hbudget
  calc
    _ ≤ τ * Fintype.card (Face k I) * (n : ℝ) ^ k +
        ∑ e : Face k I,
          ((irregularColourAssignments (ofAssignment (P.restrict e.val)) (f e)
            (FaceTest q e) ε).card : ℝ) := by
      simpa only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_left_comm, mul_assoc] using hsum
    _ ≤ τ * Fintype.card (Face k I) * (n : ℝ) ^ k +
        (ν / θ) * Fintype.card (Face k I) * (n : ℝ) ^ k := add_le_add le_rfl hbad
    _ = _ := by ring

omit [∀ i, Nonempty (V i)] in
/-- A surviving point selects precisely the regular dense reduced tuple
over its actual common lower profile. -/
theorem Labeling.cleanedHostRelations_selected
    {r : ℕ} (P : Labeling V (r + 1) a)
    (hatop : 0 < a (r + 1))
    (hsurj : ∀ e : Face (r + 1) I, Function.Surjective (P.topLabel e))
    (G : KGraph (r + 2) (Sigma V)) (q : ℕ) (ε τ : ℝ)
    (x : ∀ i, V i) (e : Face (r + 2) I)
    (hx : globalRestrict x e.val ∈ P.cleanedHostRelations G q ε τ e) :
    let pfull := ofAssignment P x
    let p := truncateProfile pfull (Nat.le_succ r)
    let A := (P.topFacePartition hatop hsurj).regularReduced
      (fun X => relation (P.truncate (Nat.le_succ r)) p X.val)
      (fun X => relation (P.truncate (Nat.le_succ r)) p X.val ∩ hostRelation G X.val)
      (fun X _ => FaceTest q X) ε τ
    A.sectionTuple (topProfileLabel pfull) e ∈ A.tuples e := by
  let B := P.topFacePartition hatop hsurj
  let pfull := ofAssignment P x
  let p := truncateProfile pfull (Nat.le_succ r)
  let Ω := relation (P.truncate (Nat.le_succ r)) p e.val
  let E := hostRelation G e.val
  let z : B.Profile e := fun i => topProfileLabel pfull (KGraph.faceTuple e.val e.property i)
  have hcell : B.cellEdges e Ω z =
      labelCell (ofAssignment (P.restrict e.val))
        (ofAssignment (P.restrict e.val) (globalRestrict x e.val)) := by
    rw [topFacePartition_cellEdges_section P hatop hsurj p (topProfileLabel pfull) e,
      extendProfile_truncate_top]
    rw [ofAssignment_restrict, local_labelCell_eq_fiber, fiber_restrict_eq_relation]
  have hgood := (mem_cleanCellAssignments _ _ _ _ _ _).mp hx
  have hreg : B.PolyadRegular e Ω (Ω ∩ E) (fun _ => FaceTest q e) ε z := by
    apply (regularOn_inter_superset_iff (Finset.filter_subset _ Ω)).mpr
    change RegularOn E (B.cellEdges e Ω z) (FaceTest q e)
      (relativeDensity E (B.cellEdges e Ω z)) ε
    rw [hcell]
    exact hgood.2.1
  have hEdgeCell : B.cellEdges e (Ω ∩ E) z = E ∩ B.cellEdges e Ω z := by
    ext y
    simp only [FacePartition.cellEdges, Finset.mem_filter, Finset.mem_inter]
    tauto
  change z ∈ B.denseProfiles e Ω (Ω ∩ E) (B.PolyadRegular e Ω (Ω ∩ E)
    (fun _ => FaceTest q e) ε) τ
  apply (B.mem_denseProfiles e Ω (Ω ∩ E) _ τ z).mpr
  refine ⟨hreg, ?_⟩
  rw [hEdgeCell, hcell]
  exact hgood.2.2

end SingletonTransfer.Regularity.ComplexPartition
