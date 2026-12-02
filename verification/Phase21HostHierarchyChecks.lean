module

public import SingletonTransfer.Regularity.HierarchyHostRegularity

/-!
Kernel applications of the uniform actual-hierarchy endpoints. The host
edge and nonedge relations use the same output, and coarse/fine schedules
may depend on the full size vectors without a monotonicity hypothesis.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.ComplexPartition

namespace Phase21HostHierarchyChecks

attribute [local instance] Classical.propDecidable

private def alphabet (j : ℕ) : ℕ := if j = 1 then 1 else 2

-- Both colours of an actual three-graph are handled by one hierarchy.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P₀ : Labeling V 2 alphabet) (G : KGraph 3 (Sigma V)),
        ∃ (Q : FacePartition 3 I V) (R : Labeling V 2 (absorbedAlphabet alphabet 3 t)),
          (∀ X, Q.size X ≤ t) ∧ R.Refines P₀ ∧
          ∀ e : Face 3 I,
            ((irregularAssignments (ofAssignment (R.restrict e.val))
                (LocalVertices.hostRelation G e.val) (FacePartition.FaceTest 7 e)
                (1 / 100)).card : ℝ) / Fintype.card (LocalVertices V e.val) < 1 / 100 ∧
            ((irregularAssignments (ofAssignment (R.restrict e.val))
                (Finset.univ \ LocalVertices.hostRelation G e.val)
                (FacePartition.FaceTest 7 e) (1 / 100)).card : ℝ) /
                  Fintype.card (LocalVertices V e.val) < 1 / 100 := by
  obtain ⟨t, ht, h⟩ := exists_host_hierarchy_regularity_bound 3 I alphabet 2
    (by decide) (fun _ => 7) (δ := 1 / 100) (by norm_num)
  refine ⟨t, ht, ?_⟩
  intro V _ _ P₀ G
  let E (b : Bool) (e : Face 3 I) := if b then LocalVertices.hostRelation G e.val
    else Finset.univ \ LocalVertices.hostRelation G e.val
  obtain ⟨Q, R, hsize, hR, _hlower, _hcells, hreg⟩ :=
    h V Bool (by simp) P₀ E
  exact ⟨Q, R, hsize, hR, fun e => ⟨hreg true e, hreg false e⟩⟩

-- The first and second size vectors can change the requested test count.
private def testSchedule {I : Type} [Fintype I]
    (b c : Face 2 I → ℕ) : ℕ := if (∑ X, b X) < ∑ X, c X then 3 else 1

private def errorSchedule {I : Type} [Fintype I] (b : Face 2 I → ℕ) : ℝ :=
  1 / (1 + (∑ X, b X : ℕ))

private theorem errorSchedule_pos {I : Type} [Fintype I] (b : Face 2 I → ℕ) :
    0 < errorSchedule b := by unfold errorSchedule; positivity

-- The actual coarse/fine hierarchies refine one another and have the
-- requested summed density-change budget for a whole family of relations.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P₀ : Labeling V 2 alphabet)
        (E : Bool → ∀ e : Face 3 I, Finset (LocalVertices V e.val)),
        ∃ C D : Labeling V 2 (absorbedAlphabet alphabet 3 t),
          C.Refines P₀ ∧ D.Refines C ∧
          (∑ j, ∑ e : Face 3 I,
            ((densityChangeAssignments (ofAssignment (C.restrict e.val))
              (ofAssignment (D.restrict e.val)) (E j e) (1 / 10)).card : ℝ) /
                Fintype.card (LocalVertices V e.val)) ≤ 1 / 100 := by
  obtain ⟨t, ht, h⟩ := exists_two_scale_host_hierarchy_bound 3 I alphabet 2
    (by decide) testSchedule errorSchedule errorSchedule_pos
    (ε := 1 / 100) (η := 1 / 10) (by norm_num) (by norm_num)
  refine ⟨t, ht, ?_⟩
  intro V _ _ P₀ E
  obtain ⟨_P, _Q, C, D, _hP, _hQ, hC, hDC, _hlower, _hcells, _hreg, hchange⟩ :=
    h V Bool (by simp) P₀ E
  exact ⟨C, D, hC, hDC, hchange⟩

-- No surjectivity of the original hierarchy labels is assumed by the bound.
example (I : Type) [Fintype I] [LinearOrder I] :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (P₀ : Labeling V 2 (fun _ => 5)),
        ∃ Q : FacePartition 3 I V, Q.CapturesHierarchy P₀ ∧ ∀ X, Q.size X ≤ t := by
  obtain ⟨t, ht, h⟩ := exists_hierarchy_face_regularity_bound 3 I (fun _ => 5) 0
    (fun _ => 1) (δ := 1) (by norm_num)
  refine ⟨t, ht, ?_⟩
  intro V _ _ P₀
  obtain ⟨Q, hQ, hsize, _hreg⟩ :=
    h V Empty (by simp) P₀ (fun j => nomatch j)
  exact ⟨Q, hQ, hsize⟩

end Phase21HostHierarchyChecks
