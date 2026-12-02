module

public import SingletonTransfer.Regularity.ScheduledHostRegularity

/-!
Kernel examples distinguish the actual output schedule from its bounding
envelope. A nonmonotone schedule is covered, as are an empty index space,
constant schedules, and a rapidly growing request on the full output vector.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity
open scoped BigOperators

namespace Phase16ScheduleChecks

attribute [local instance] Classical.propDecidable

def nonmonotone (a : Fin 1 → ℕ) : ℕ :=
  if a 0 = 1 then 5 else if a 0 = 2 then 2 else 0

-- 1. The requested test count need not increase with the face sizes.
example : nonmonotone (fun _ => 2) < nonmonotone (fun _ => 1) := by
  norm_num [nonmonotone]

-- 2. The envelope bounds all smaller vectors, and can exceed the actual request.
example : testScheduleBound nonmonotone 2 = 5 ∧ nonmonotone (fun _ => 2) = 2 := by
  constructor
  · apply Nat.le_antisymm
    · apply Finset.sup_le
      intro a _
      simp only [nonmonotone]
      split_ifs <;> norm_num
    · have h := testSchedule_le nonmonotone (fun _ => 1) (s := 2) (by decide)
      simpa only [nonmonotone, ↓reduceIte] using h
  · norm_num [nonmonotone]

-- 3. The zero-size box contains only the all-zero vector.
example : testScheduleBound nonmonotone 0 = 0 := by
  apply Nat.eq_zero_of_le_zero
  apply Finset.sup_le
  intro a _
  simp [nonmonotone]

-- 4. Constant schedules reproduce the old numerical refinement bound exactly.
example (k q t n : ℕ) :
    scheduledFaceRefinementBound (J := Fin 3) k (fun _ => q) t n =
      faceRefinementBound k q t n :=
  scheduledFaceRefinementBound_const k q t n

-- 5. An empty face index set still has its unique size vector.
example (r : (Fin 0 → ℕ) → ℕ) (s : ℕ) :
    testScheduleBound r s = r (fun i => Fin.elim0 i) := by
  have hr : r = fun _ => r (fun i => Fin.elim0 i) := by
    funext a
    congr 1
    funext i
    exact Fin.elim0 i
  rw [hr, testScheduleBound_const]

-- 6. The requested number of tests is evaluated after P is produced,
-- even when it grows exponentially with the sum of all face-class sizes.
example {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℕ, 0 < t ∧
      ∀ (V : Fin 3 → Type) [∀ i, Fintype (V i)] [∀ i, Nonempty (V i)]
        (E : ∀ e : Face 3 (Fin 3), Finset (LocalVertices V e.val)),
        ∃ P : FacePartition 3 (Fin 3) V,
          (∀ X, P.size X ≤ t) ∧ ∀ e,
            P.badMass e (E e) (2 ^ ∑ X, P.size X) δ < δ :=
  FacePartition.exists_scheduled_face_regularity_bound 3 3
    (fun a => 2 ^ ∑ X, a X) hδ

end Phase16ScheduleChecks
