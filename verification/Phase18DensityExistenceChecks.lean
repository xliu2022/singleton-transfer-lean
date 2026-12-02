module

public import SingletonTransfer.Regularity.TwoScaleDensity
public import SingletonTransfer.Regularity.TrivialPartition

/-! Applications of the uniform and explicit-bound two-scale density theorems.
The error schedule oscillates with the coarse label count, and the test count
uses both actual output size vectors. -/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.FacePartition

attribute [local instance] Classical.propDecidable

private def firstFace : Face 1 (Fin 2) := ⟨{0}, by simp⟩

private def errorSchedule (a : Face 1 (Fin 2) → ℕ) : ℝ :=
  if a firstFace % 2 = 0 then 1 / 7 else 1 / 5

private theorem errorSchedule_pos (a : Face 1 (Fin 2) → ℕ) : 0 < errorSchedule a := by
  unfold errorSchedule
  split_ifs <;> norm_num

private def testSchedule (a b : Face 1 (Fin 2) → ℕ) : ℕ :=
  1 + a firstFace + b firstFace

-- The schedule decreases and then increases on successive positive constant vectors.
example : errorSchedule (fun _ => 2) < errorSchedule (fun _ => 1) ∧
    errorSchedule (fun _ => 2) < errorSchedule (fun _ => 3) := by
  norm_num [errorSchedule]

-- One bound is chosen before all clusters, initial partitions and two-colour data.
example (k : ℕ) (I : Type) [Fintype I] [LinearOrder I]
    (r : (Face (k - 1) I → ℕ) → (Face (k - 1) I → ℕ) → ℕ)
    (δ : (Face (k - 1) I → ℕ) → ℝ) (hδ : ∀ a, 0 < δ a) :
    ∃ t : ℕ, 1 ≤ t ∧
      ∀ (V : I → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (J : Type) [Fintype J], Fintype.card J ≤ 2 →
        ∀ (P₀ : FacePartition k I V), (∀ X, P₀.size X ≤ 1) →
        ∀ (E : J → ∀ e : Face k I, Finset (LocalVertices V e.val)),
        ∃ P Q : FacePartition k I V, P.Refines P₀ ∧ Q.Refines P ∧
          (∀ j e, Q.badMass e (E j e) (r P.size Q.size)
            (δ P.size) < δ P.size) ∧
          (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
          (∑ j, ∑ e : Face k I,
            ((densityChangeSet P Q e (E j e) (1 / 4)).card : ℝ) /
              Fintype.card (LocalVertices V e.val)) ≤ 1 / 8 := by
  exact exists_two_scale_density_bound k I 2 1 r δ hδ
    (ε := 1 / 8) (η := 1 / 4) (by norm_num) (by norm_num)

private abbrev Classes (_ : Fin 2) := Fin 2
private def initial := FacePartition.trivial 2 (Fin 2) Classes

private theorem card_four (e : Face 2 (Fin 2))
    (F : Fintype (LocalVertices Classes e.val)) :
    @Fintype.card (LocalVertices Classes e.val) F = 4 := by
  let G : Fintype (LocalVertices Classes e.val) := by
    clear F
    infer_instance
  have hF : F = G := Subsingleton.elim _ _
  rw [hF]
  clear hF F
  change Fintype.card (e.val → Fin 2) = 4
  simp [e.property]

private def parityEdges (j : Fin 2) (e : Face 2 (Fin 2)) :
    Finset (LocalVertices Classes e.val) :=
  Finset.univ.filter fun a => (∑ i : e.val, (a i).val) % 2 = j.val

-- The two actual edge sets are complements, including all crossing assignments.
example (e : Face 2 (Fin 2)) : parityEdges 1 e = Finset.univ \ parityEdges 0 e := by
  ext a
  simp only [parityEdges, Finset.mem_filter, Finset.mem_univ, true_and,
    Fin.val_one, Fin.val_zero, Finset.mem_sdiff]
  have h := Nat.mod_lt (∑ i : e.val, (a i).val) (by decide : 0 < 2)
  omega

-- The explicit numerical stopping condition is strict at L=257.
example : (2 : ℝ) < ((1 / 8) * (1 / 4) ^ 2) * (257 : ℝ) := by norm_num

-- The uniform API gives actual simultaneous parity edge/nonedge regularity and density control.
example : ∃ P Q : FacePartition 2 (Fin 2) Classes,
    P.Refines initial ∧ Q.Refines P ∧
      (∀ j e, Q.badMass e (parityEdges j e) (testSchedule P.size Q.size)
        (errorSchedule P.size) < errorSchedule P.size) ∧
      (∑ j : Fin 2, ∑ e : Face 2 (Fin 2),
        ((densityChangeSet P Q e (parityEdges j e) (1 / 4)).card : ℝ) /
          Fintype.card (LocalVertices Classes e.val)) ≤ 1 / 8 := by
  obtain ⟨t, _ht, h⟩ := exists_two_scale_density_bound 2 (Fin 2) 2 1
    testSchedule errorSchedule errorSchedule_pos (ε := 1 / 8) (η := 1 / 4)
    (by norm_num) (by norm_num)
  obtain ⟨P, Q, hP, hQP, hreg, _hsizeP, _hsizeQ, hchange⟩ :=
    h Classes (Fin 2) (by decide) initial (by intro X; exact le_rfl) parityEdges
  refine ⟨P, Q, hP, hQP, hreg, ?_⟩
  simp only [card_four] at hchange ⊢
  exact hchange
