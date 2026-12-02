module

public import SingletonTransfer.Regularity.FaceRegularity
public import SingletonTransfer.Regularity.FaceRefinementCliqueTests
public import SingletonTransfer.Regularity.TrivialPartition
public import Mathlib.Tactic.FinCases
public import Mathlib.SetTheory.Cardinal.Finite

/-!
Kernel checks of attained-label compression and actual face-test semantics.
Two identical tests on a singleton face distinguish only two patterns, not
all four possible membership-bit strings. Empty test families add no labels.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open SingletonTransfer.Regularity.FacePartition

namespace Phase15RefinementChecks

abbrev P : FacePartition 2 (Fin 2) (fun _ => Fin 2) :=
  FacePartition.trivial 2 (Fin 2) (fun _ => Fin 2)

def firstFace : Face 1 (Fin 2) := ⟨{0}, by decide⟩
def edge : Face 2 (Fin 2) := ⟨Finset.univ, by decide⟩
def firstCoordinate : firstFace.val := ⟨0, by simp [firstFace]⟩

instance : Subsingleton firstFace.val := by
  constructor
  intro a b
  apply Subtype.ext
  have ha : a.val = 0 := by simpa [firstFace] using a.property
  have hb : b.val = 0 := by simpa [firstFace] using b.property
  exact ha.trans hb.symm

def repeatedZeroTests (X : Face 1 (Fin 2)) (_ : Fin 2) :
    Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X.val) := {fun _ => 0}

theorem singleton_assignment_eq (a : LocalVertices (fun _ : Fin 2 => Fin 2) firstFace.val) :
    a = (fun _ => a firstCoordinate) := by
  funext i
  rw [Subsingleton.elim i firstCoordinate]

theorem splitLabel_repeated_injective :
    Function.Injective (P.splitLabel repeatedZeroTests firstFace) := by
  intro a b h
  have hbit := congrFun (congrArg Prod.snd h) (0 : Fin 2)
  have hz : (a = fun _ => 0) ↔ (b = fun _ => 0) := by
    have hm := decide_eq_decide.mp hbit
    simpa only [repeatedZeroTests, Finset.mem_singleton] using hm
  have hzero (c : LocalVertices (fun _ : Fin 2 => Fin 2) firstFace.val) :
      c = (fun _ => 0) ↔ c firstCoordinate = 0 := by
    constructor
    · intro hc
      rw [hc]
    · intro hc
      rw [singleton_assignment_eq c, hc]
  rw [hzero, hzero] at hz
  have hab : a firstCoordinate = b firstCoordinate := by
    generalize ha : a firstCoordinate = ca at hz ⊢
    generalize hb : b firstCoordinate = cb at hz ⊢
    fin_cases ca <;> fin_cases cb <;> simp_all
  rw [singleton_assignment_eq a, singleton_assignment_eq b, hab]

-- 1. No witness bits preserve the exact number of nonempty face labels.
example (S : ∀ X : Face 1 (Fin 2),
    Fin 0 → Finset (LocalVertices (fun _ : Fin 2 => Fin 2) X.val)) :
    (P.refineWitnesses S).size firstFace = 1 := by
  rw [P.refineWitnesses_zero_size]
  rfl

-- 2. Repeated bits give two attained patterns, not four formal bit strings.
example : (P.refineWitnesses repeatedZeroTests).size firstFace = 2 := by
  classical
  simp only [refineWitnesses, Fintype.card_eq_nat_card]
  have hc := (Nat.card_congr
    (Equiv.ofInjective (P.splitLabel repeatedZeroTests firstFace)
      splitLabel_repeated_injective)).symm
  calc
    _ = Nat.card (LocalVertices (fun _ : Fin 2 => Fin 2) firstFace.val) := hc
    _ = 2 := by
      let e : LocalVertices (fun _ : Fin 2 => Fin 2) firstFace.val ≃ Fin 2 :=
        { toFun := fun a => a firstCoordinate
          invFun := fun b _ => b
          left_inv := fun a => (singleton_assignment_eq a).symm
          right_inv := fun _ => rfl }
      exact (Nat.card_congr e).trans (Nat.card_fin 2)

-- 3. On two clusters, two repeated tests give one actual clique domain.
example : witnessUnion repeatedZeroTests edge =
    LocalVertices.cliqueDomain (fun X => repeatedZeroTests X 0) edge.val := by
  rw [witnessUnion_eq_cliqueUnion (by decide) repeatedZeroTests edge]
  ext a
  simp only [LocalVertices.mem_cliqueUnion, repeatedZeroTests, exists_const]

-- 4. Actual attained-label compression retains surjectivity on every face.
example : ∀ X, Function.Surjective ((P.refineWitnesses repeatedZeroTests).label X) :=
  (P.refineWitnesses repeatedZeroTests).label_surjective

-- 5. One iteration count chosen from δ works before the actual edge set.
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ L : ℕ, ∀ E : Finset (LocalVertices (fun _ : Fin 2 => Fin 2) edge.val),
      ∃ Q : FacePartition 2 (Fin 2) (fun _ => Fin 2), Q.Refines P ∧
        (∀ X, Q.size X ≤ faceRefinementBound 2 2 1 L) ∧
          Q.badMass edge E 2 δ < δ := by
  obtain ⟨L, hL⟩ := exists_uniform_face_regularity_bound hδ
  refine ⟨L, ?_⟩
  intro E
  exact hL 2 2 1 (Fin 2) (fun _ => Fin 2) P edge E (fun _ => le_rfl)

end Phase15RefinementChecks
