module

public import SingletonTransfer.Structure.EditPairDegree
public import SingletonTransfer.Structure.JoinLabelMatching
public import SingletonTransfer.Structure.JoinPartitionEdit
public import Mathlib.Data.Finset.Max

/-!
# The actual finite anchor partition

A vertex belongs to the first anchor with which it has low pair degree, or
to the data part if there is no such anchor.  The witness event and all parts
are defined directly from the host graph's normalized pair degrees.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open scoped BigOperators

universe u
attribute [local instance] Classical.propDecidable
variable {k q : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def lowAnchorSet (G : KGraph k V) (θ : ℝ) (a : Fin q → V) (x : V) : Finset (Fin q) :=
  Finset.univ.filter (fun i => normalizedPairDegree G (a i) x < θ)

@[simp] theorem mem_lowAnchorSet (G : KGraph k V) (θ : ℝ) (a : Fin q → V)
    (x : V) (i : Fin q) :
    i ∈ lowAnchorSet G θ a x ↔ normalizedPairDegree G (a i) x < θ := by
  simp only [lowAnchorSet, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The least low-degree anchor, or `none` for the data region. -/
def anchorLabel (G : KGraph k V) (θ : ℝ) (a : Fin q → V) (x : V) : Option (Fin q) :=
  if h : (lowAnchorSet G θ a x).Nonempty then some ((lowAnchorSet G θ a x).min' h) else none

theorem anchorLabel_eq_none (G : KGraph k V) (θ : ℝ) (a : Fin q → V) (x : V) :
    anchorLabel G θ a x = none ↔ ∀ i, θ ≤ normalizedPairDegree G (a i) x := by
  constructor
  · intro hnone i
    by_contra! hi
    have hs : (lowAnchorSet G θ a x).Nonempty := ⟨i, (mem_lowAnchorSet _ _ _ _ _).mpr hi⟩
    simp only [anchorLabel, dite_eq_left hs, Option.some_ne_none] at hnone
  · intro hall
    have hs : ¬(lowAnchorSet G θ a x).Nonempty := by
      rintro ⟨i, hi⟩
      exact (not_lt.mpr (hall i)) ((mem_lowAnchorSet _ _ _ _ _).mp hi)
    simp only [anchorLabel, dite_eq_right hs]

theorem anchorLabel_eq_some (G : KGraph k V) (θ : ℝ) (a : Fin q → V) (x : V)
    (i : Fin q) :
    anchorLabel G θ a x = some i ↔
      normalizedPairDegree G (a i) x < θ ∧
        ∀ j, j < i → θ ≤ normalizedPairDegree G (a j) x := by
  constructor
  · intro hi
    unfold anchorLabel at hi
    split at hi
    next hs =>
      have he := Option.some.inj hi
      have hmem := Finset.min'_mem (lowAnchorSet G θ a x) hs
      rw [he] at hmem
      refine ⟨(mem_lowAnchorSet _ _ _ _ _).mp hmem, ?_⟩
      intro j hji
      by_contra! hj
      have hjmem := (mem_lowAnchorSet G θ a x j).mpr hj
      have hmin := Finset.min'_le (lowAnchorSet G θ a x) j hjmem
      rw [he] at hmin
      exact (not_le.mpr hji) hmin
    next hs => cases hi
  · rintro ⟨hi, hprev⟩
    have himem := (mem_lowAnchorSet G θ a x i).mpr hi
    have hs : (lowAnchorSet G θ a x).Nonempty := ⟨i, himem⟩
    have hmin := Finset.min'_le (lowAnchorSet G θ a x) i himem
    have hle : i ≤ (lowAnchorSet G θ a x).min' hs := by
      by_contra! hlt
      have hm := (mem_lowAnchorSet _ _ _ _ _).mp (Finset.min'_mem _ hs)
      exact (not_lt.mpr (hprev _ hlt)) hm
    have he : (lowAnchorSet G θ a x).min' hs = i := le_antisymm hmin hle
    simp only [anchorLabel, dite_eq_left hs, he]

def anchorRootSet (G : KGraph k V) (θ : ℝ) (a : Fin q → V) (i : Fin q) : Finset V :=
  labelFiber (anchorLabel G θ a) (some i)

def anchorDataSet (G : KGraph k V) (θ : ℝ) (a : Fin q → V) : Finset V :=
  labelFiber (anchorLabel G θ a) none

@[simp] theorem mem_anchorRootSet (G : KGraph k V) (θ : ℝ) (a : Fin q → V)
    (i : Fin q) (x : V) :
    x ∈ anchorRootSet G θ a i ↔ normalizedPairDegree G (a i) x < θ ∧
      ∀ j, j < i → θ ≤ normalizedPairDegree G (a j) x := by
  simp only [anchorRootSet, labelFiber, Finset.mem_filter, Finset.mem_univ,
    true_and, anchorLabel_eq_some]

@[simp] theorem mem_anchorDataSet (G : KGraph k V) (θ : ℝ) (a : Fin q → V) (x : V) :
    x ∈ anchorDataSet G θ a ↔ ∀ i, θ ≤ normalizedPairDegree G (a i) x := by
  simp only [anchorDataSet, labelFiber, Finset.mem_filter, Finset.mem_univ,
    true_and, anchorLabel_eq_none]

/-- The construction is a genuine partition of the entire vertex set. -/
theorem card_anchor_partition (G : KGraph k V) (θ : ℝ) (a : Fin q → V) :
    (anchorDataSet G θ a).card + ∑ i : Fin q, (anchorRootSet G θ a i).card = Fintype.card V := by
  simpa only [Fintype.sum_option, anchorDataSet, anchorRootSet] using
    sum_card_labelFiber (anchorLabel G θ a)

def AnchorWitness (G : KGraph k V) (θ : ℝ) (a u : Fin q → V) : Prop :=
  (∀ i, normalizedPairDegree G (a i) (u i) < θ) ∧
    ∀ i j, i < j → θ ≤ normalizedPairDegree G (a i) (a j)

def anchorWitnesses (G : KGraph k V) (θ : ℝ) : Finset ((Fin q → V) × (Fin q → V)) :=
  Finset.univ.filter (fun p => AnchorWitness G θ p.1 p.2)

@[simp] theorem mem_anchorWitnesses (G : KGraph k V) (θ : ℝ)
    (p : (Fin q → V) × (Fin q → V)) :
    p ∈ anchorWitnesses G θ ↔ AnchorWitness G θ p.1 p.2 := by
  simp only [anchorWitnesses, Finset.mem_filter, Finset.mem_univ, true_and]

/-- On the witness event, each anchor lies in its own selected root part. -/
theorem anchor_mem_root_of_witness (G : KGraph k V) {θ : ℝ} (hθ : 0 < θ)
    {a u : Fin q → V} (hw : AnchorWitness G θ a u) (i : Fin q) :
    a i ∈ anchorRootSet G θ a i := by
  apply (mem_anchorRootSet _ _ _ _ _).mpr
  exact ⟨by simpa only [normalizedPairDegree_self] using hθ, fun j hj => hw.2 j i hj⟩

theorem anchors_injective_of_witness (G : KGraph k V) {θ : ℝ} (hθ : 0 < θ)
    {a u : Fin q → V} (hw : AnchorWitness G θ a u) : Function.Injective a := by
  intro i j hij
  have hi := anchor_mem_root_of_witness G hθ hw i
  have hj := anchor_mem_root_of_witness G hθ hw j
  change a i ∈ labelFiber (anchorLabel G θ a) (some i) at hi
  change a j ∈ labelFiber (anchorLabel G θ a) (some j) at hj
  have hi' := (Finset.mem_filter.mp hi).2
  have hj' := (Finset.mem_filter.mp hj).2
  rw [hij, hj'] at hi'
  exact (Option.some.inj hi').symm

/-- Replace the cross-part edge rule according to the actual recovered partition. -/
def anchorJoin (G : KGraph k V) (θ : ℝ) (a : Fin q → V) : KGraph k V :=
  partitionJoin (anchorLabel G θ a) G

end SingletonTransfer.KGraph
