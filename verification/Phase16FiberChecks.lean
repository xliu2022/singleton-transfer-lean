module

public import SingletonTransfer.Regularity.FiberFaceTests
public import SingletonTransfer.Regularity.ComplexCliqueDomains

/-!
Finite checks for empty inside/outside choices, heterogeneous cluster
sizes, actual sparse fibers, and the proper-face hypothesis in the
geometric test representation.
-/

@[expose] public section

noncomputable section

open SingletonTransfer SingletonTransfer.Regularity SingletonTransfer.Regularity.LocalVertices

namespace Phase16FiberChecks

-- 1. An empty selected index set has one choice even when every cluster is empty.
example : Fintype.card (LocalVertices (fun _ : Fin 2 => Fin 0) ∅) = 1 := by
  simp [LocalVertices]

-- 2. Empty clusters give no global choices, and the entire fiber sum is zero.
example : (∑ b : LocalVertices (fun _ : Fin 2 => Fin 0) (Finset.univ \ ∅),
    (fiber (∅ : Finset (Fin 2 → Fin 0)) ∅ b).card) = 0 := by
  rw [@sum_card_fiber (Fin 2) (fun _ => Fin 0) (instDecidableEqFin 2)
    inferInstance inferInstance ∅ ∅]
  rfl

def whole : Face 2 (Fin 2) := ⟨Finset.univ, by decide⟩
def noOutside : LocalVertices (fun _ : Fin 2 => Fin 2) (Finset.univ \ whole.val) :=
  fun i => False.elim (by simpa [whole] using i.property)

-- 3. With no outside coordinates, the full two-by-two space has four choices.
example : (fiber (Finset.univ : Finset (Fin 2 → Fin 2)) whole.val noOutside).card = 4 := by
  rw [fiber_univ, Finset.card_univ]
  simp only [LocalVertices, Fintype.card_pi, Fintype.card_fin]
  change (∏ i : (Finset.univ : Finset (Fin 2)), 2) = 4
  norm_num

def sizes (i : Fin 3) : ℕ := i.val + 1
def firstTwo : Finset (Fin 3) := {0, 1}

-- 4. Splitting cluster sizes 1,2,3 retains the actual factorization 6=2*3.
example : Fintype.card (∀ i : Fin 3, Fin (sizes i)) = 6 ∧
    Fintype.card (LocalVertices (fun i : Fin 3 => Fin (sizes i)) firstTwo) = 2 ∧
    Fintype.card (LocalVertices (fun i : Fin 3 => Fin (sizes i))
      (Finset.univ \ firstTwo)) = 3 := by
  simp only [LocalVertices, Fintype.card_pi, Fintype.card_fin]
  constructor
  · decide
  · constructor <;> rw [Finset.prod_coe_sort] <;> decide

def diagonal : Finset (Fin 2 → Fin 2) := {fun _ => 0, fun _ => 1}

-- 5. The two diagonal assignments are counted exactly once by their outside fibers.
example : (∑ b : LocalVertices (fun _ : Fin 2 => Fin 2) (Finset.univ \ {0}),
    (fiber diagonal {0} b).card) = 2 := by
  rw [@sum_card_fiber (Fin 2) (fun _ => Fin 2) (instDecidableEqFin 2)
    inferInstance inferInstance diagonal {0}]
  have hne : (fun _ : Fin 2 => (0 : Fin 2)) ≠ fun _ => 1 := by
    intro h
    have hv := congrFun h 0
    contradiction
  simp [diagonal, hne]

def zeroRelation (Y : Finset (Fin 2)) : Finset (LocalVertices (fun _ : Fin 2 => Fin 2) Y) :=
  Finset.univ.filter fun a => ∀ i, a i = 0

def allZero : LocalVertices (fun _ : Fin 2 => Fin 2) whole.val := fun _ => 0
def allOne : LocalVertices (fun _ : Fin 2 => Fin 2) whole.val := fun _ => 1

-- 6. A proper singleton constraint gives a genuine, nontrivial face test.
example :
    FacePartition.FaceTest 1 whole
      (fiber (globalDomain zeroRelation {{0}}) whole.val noOutside) ∧
    allZero ∈ fiber (globalDomain zeroRelation {{0}}) whole.val noOutside ∧
    allOne ∉ fiber (globalDomain zeroRelation {{0}}) whole.val noOutside := by
  refine ⟨?_, ?_, ?_⟩
  · have ht := fiber_globalDomain_isFaceTest whole (by decide) zeroRelation {{0}}
      (by intro Y hY; simp only [Finset.mem_singleton] at hY; subst Y; decide)
      (fun i => False.elim (by simpa [whole] using i.property))
    convert ht using 1
    ext a
    simp only [mem_fiber, mem_globalDomain, Finset.mem_singleton, forall_eq]
    apply Iff.of_eq
    apply congrArg (fun g : Fin 2 → Fin 2 => globalRestrict g {0} ∈ zeroRelation {0})
    funext i
    simp [joinGlobal, whole]
  · rw [mem_fiber, mem_globalDomain]
    intro Y hY
    simp only [Finset.mem_singleton] at hY
    subst Y
    simp only [zeroRelation, Finset.mem_filter, Finset.mem_univ, true_and]
    intro i
    change joinGlobal whole.val allZero noOutside i.val = 0
    simp [joinGlobal, whole, allZero]
  · intro ha
    have h := (mem_globalDomain zeroRelation {{0}} _).mp
      ((mem_fiber _ whole.val noOutside allOne).mp ha) {0} (by simp)
    have hz := (Finset.mem_filter.mp h).2 ⟨0, by simp⟩
    change joinGlobal whole.val allOne noOutside 0 = 0 at hz
    norm_num [joinGlobal, whole, allOne] at hz

def singletonFace : Face 1 (Fin 1) := ⟨{0}, by decide⟩
def singletonZero : LocalVertices (fun _ : Fin 1 => Fin 2) singletonFace.val := fun _ => 0
def singletonOne : LocalVertices (fun _ : Fin 1 => Fin 2) singletonFace.val := fun _ => 1

-- 7. A constraint on the whole one-point face need not be a FaceTest 1.
example : ¬ FacePartition.FaceTest 1 singletonFace ({singletonZero}) := by
  intro h
  obtain ⟨S, hS⟩ := (FacePartition.faceTest_one_iff_cliqueDomain
    (by decide : 0 < 1) singletonFace {singletonZero}).mp h
  have hzero : singletonZero ∈ cliqueDomain S singletonFace.val := by
    rw [hS]
    simp
  have hone : singletonOne ∈ cliqueDomain S singletonFace.val := by
    apply (mem_cliqueDomain S singletonFace.val singletonOne).mpr
    intro X hX
    have he : restrict hX singletonOne = restrict hX singletonZero := by
      funext i
      have hx : X.val = ∅ := Finset.card_eq_zero.mp X.property
      exact False.elim ((Finset.nonempty_iff_ne_empty.mp ⟨i.val, i.property⟩) hx)
    rw [he]
    exact (mem_cliqueDomain S singletonFace.val singletonZero).mp hzero X hX
  rw [hS, Finset.mem_singleton] at hone
  have hv := congrFun hone ⟨0, by simp [singletonFace]⟩
  norm_num [singletonOne, singletonZero] at hv

end Phase16FiberChecks
