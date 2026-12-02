module

public import SingletonTransfer.Regularity.TwoScaleFaceRegularity

/-!
Kernel checks for energy stabilization and actual coarse/fine regularity.
The examples retain the dependence of the fine error on the coarse output,
preserve an arbitrary initial partition, and allow nonmonotone schedules.
-/

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer SingletonTransfer.Regularity

namespace Phase18TwoScaleChecks

attribute [local instance] Classical.propDecidable

def nonmonotoneStep (t : ℕ) : ℕ := if t = 0 then 2 else 1

-- 1. A decreasing step bound is allowed; the first jump can be unstable.
example : ∃ P Q : Fin 2, Q = 1 ∧ P.val ≤ Q.val ∧
    (Q.val : ℝ) / 4 - P.val / 4 ≤ 1 / 8 := by
  have henergy (P : Fin 2) : (P.val : ℝ) / 4 ∈ Set.Icc (0 : ℝ) (1 / 4) := by
    have hP : P.val ≤ 1 := by omega
    have hP' : (P.val : ℝ) ≤ 1 := by exact_mod_cast hP
    constructor
    · positivity
    · linarith
  have hstep : ∀ P : Fin 2, ∀ t : ℕ, (∀ _ : Unit, P.val ≤ t) →
      ∃ Q : Fin 2, P.val ≤ Q.val ∧ Q = 1 ∧ ∀ _ : Unit, Q.val ≤ nonmonotoneStep t := by
    intro P t _
    refine ⟨1, ?_, rfl, ?_⟩
    · have hP := P.isLt
      norm_num
      omega
    · intro _
      simp only [nonmonotoneStep]
      split_ifs <;> norm_num
  obtain ⟨P, Q, _, hPQ, hQ, _, _, hgap⟩ :=
    exists_bounded_stable_pair
      (fun P : Fin 2 => fun _ : Unit => P.val) (fun P : Fin 2 => (P.val : ℝ) / 4)
      (fun Q P : Fin 2 => P.val ≤ Q.val) (fun _ Q : Fin 2 => Q = 1)
      (fun _ => le_rfl) (fun hRQ hQP => hQP.trans hRQ) henergy nonmonotoneStep hstep
      (0 : Fin 2) (t := 0) (by intro _; norm_num) (1 / 8) 3 (by norm_num)
  exact ⟨P, Q, hQ, hPQ, hgap⟩

-- 2. Zero available energy still requires one step, at every positive gap.
example {ε : ℝ} (hε : 0 < ε) : energyStepCount 0 ε = 1 ∧
    0 < ε * (energyStepCount 0 ε : ℝ) := by
  exact ⟨by simp [energyStepCount], energyStepCount_spec 0 hε⟩

def first : Face 1 (Fin 2) := ⟨{0}, by simp⟩

def coarseError (a : Face 1 (Fin 2) → ℕ) : ℝ :=
  if a first = 2 then 1 / 16 else 1 / 4

theorem coarseError_pos (a : Face 1 (Fin 2) → ℕ) : 0 < coarseError a := by
  unfold coarseError
  split_ifs <;> norm_num

def testCount (a b : Face 1 (Fin 2) → ℕ) : ℕ := a first + b first + 1

-- 3. The prescribed error decreases and then increases with the coarse size.
example : coarseError (fun _ => 1) = 1 / 4 ∧
    coarseError (fun _ => 2) = 1 / 16 ∧ coarseError (fun _ => 3) = 1 / 4 := by
  norm_num [coarseError]

abbrev Vertices (_ : Fin 2) := Fin 2

def parityEdges (e : Face 2 (Fin 2)) : Finset (LocalVertices Vertices e.val) :=
  Finset.univ.filter fun x => (∑ i : e.val, (x i).val) % 2 = 0

def edgeColours (j : Bool) (e : Face 2 (Fin 2)) : Finset (LocalVertices Vertices e.val) :=
  if j then Finset.univ \ parityEdges e else parityEdges e

-- 4. The actual edge/nonedge family has a common fine partition, with the
-- error read at its coarse predecessor and tests depending on both outputs.
example (P₀ : FacePartition 2 (Fin 2) Vertices) {t : ℕ}
    (ht : ∀ X, P₀.size X ≤ t) :
    ∃ P Q : FacePartition 2 (Fin 2) Vertices,
      P.Refines P₀ ∧ Q.Refines P₀ ∧ Q.Refines P ∧
      (∀ j e, Q.badMass e (edgeColours j e) (testCount P.size Q.size)
        (coarseError P.size) < coarseError P.size) ∧
      Q.familyEnergy edgeColours - P.familyEnergy edgeColours ≤ 1 / 4 := by
  obtain ⟨P, Q, hP, hQP, hgood, _, _, hgap⟩ :=
    P₀.exists_bounded_two_scale_face_regularity edgeColours testCount coarseError coarseError_pos
      (M := 2) (by norm_num [Face.card]) ht (1 / 4) 9 (by norm_num)
  exact ⟨P, Q, hP, hQP.trans hP, hQP, hgood, hgap⟩

-- 5. One size bound is chosen before all cluster orders, initial partitions,
-- and finite colour types of cardinality at most three.
example : ∃ t : ℕ, 3 ≤ t ∧
    ∀ (V : Fin 2 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
      (J : Type) [Fintype J], Fintype.card J ≤ 3 →
      ∀ (P₀ : FacePartition 2 (Fin 2) V), (∀ X, P₀.size X ≤ 3) →
      ∀ (E : J → ∀ e : Face 2 (Fin 2), Finset (LocalVertices V e.val)),
      ∃ P Q : FacePartition 2 (Fin 2) V, P.Refines P₀ ∧ Q.Refines P ∧
        (∀ j e, Q.badMass e (E j e) (testCount P.size Q.size)
          (coarseError P.size) < coarseError P.size) ∧
        (∀ X, P.size X ≤ t) ∧ (∀ X, Q.size X ≤ t) ∧
        Q.familyEnergy E - P.familyEnergy E ≤ 1 / 8 := by
  exact FacePartition.exists_two_scale_face_regularity_bound 2 2 3 3
    testCount coarseError coarseError_pos (by norm_num : 0 < (1 / 8 : ℝ))

end Phase18TwoScaleChecks
