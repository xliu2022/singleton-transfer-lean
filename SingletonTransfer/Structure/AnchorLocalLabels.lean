module

public import SingletonTransfer.Structure.AnchorWitnessTests

/-!
# Local Boolean descriptions of the recovered partition

Fresh vertices receive exactly the actual least-low-anchor label.  Under the
genuine kernel-join gap, a witness makes these labels agree with the original
root labels, up to the witness permutation.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Structure.AnchorWitnessSampling

open KGraph Hypergraphon
open scoped BigOperators unitInterval
attribute [local instance] Classical.propDecidable

universe u
variable {q r N : ℕ} {U : Type u} [Fintype U] [DecidableEq U]

def firstLow (P : Fin q → Prop) : Option (Fin q) :=
  if h : (Finset.univ.filter P).Nonempty then some ((Finset.univ.filter P).min' h) else none

theorem firstLow_congr {P Q : Fin q → Prop} (h : ∀ i, P i ↔ Q i) : firstLow P = firstLow Q := by
  have he : Finset.univ.filter P = Finset.univ.filter Q := by ext i; simp only [Finset.mem_filter, h]
  simp only [firstLow, he]

@[simp] theorem firstLow_false : firstLow (fun _ : Fin q => False) = none := by
  simp [firstLow]

@[simp] theorem firstLow_singleton (i : Fin q) : firstLow (fun j => j = i) = some i := by
  let : DecidablePred (fun j : Fin q => j = i) := fun _ => Classical.propDecidable _
  unfold firstLow
  split
  next h =>
    congr 1
    exact (Finset.mem_filter.mp (Finset.min'_mem _ h)).2
  next h =>
    exact False.elim (h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩)

theorem firstLow_unique {P : Fin q → Prop} (i : Fin q) (h : ∀ j, P j ↔ j = i) :
    firstLow P = some i := (firstLow_congr h).trans (firstLow_singleton i)

abbrev FreshVertex (q : ℕ) (U : Type u) := Vertex q ⊕ U
abbrev FreshPairIndex (q : ℕ) (U : Type u) := PairIndex q ⊕ (Fin q × U)

def freshEndpoints (q : ℕ) : FreshPairIndex q U → MomentAttachment.Pair (FreshVertex q U)
  | Sum.inl p => ⟨(Sum.inl (pairEndpoints q p).val.1, Sum.inl (pairEndpoints q p).val.2),
      fun h => (pairEndpoints q p).property (Sum.inl.inj h)⟩
  | Sum.inr iu => ⟨(Sum.inl (Sum.inl iu.1), Sum.inr iu.2), Sum.inl_ne_inr⟩

def freshWitness {E : Type*} (bits : E ⊕ FreshPairIndex q U → Bool) : Prop :=
  Truth (fun p => bits (Sum.inr (Sum.inl p)))

def freshLabel {E : Type*} (bits : E ⊕ FreshPairIndex q U → Bool) (u : U) : Option (Fin q) :=
  firstLow (fun i => bits (Sum.inr (Sum.inr (i, u))) = true)

omit [Fintype U] [DecidableEq U] in
theorem freshWitness_finite (A : KGraph (r + 3) (FreshVertex q U))
    (G : KGraph (r + 3) (Fin N)) (θ : ℝ) (f : FreshVertex q U → Fin N) :
    freshWitness (finiteThresholdBits A (freshEndpoints q) G θ f) ↔
      AnchorWitness G θ (fun i => f (Sum.inl (Sum.inl i)))
        (fun i => f (Sum.inl (Sum.inr i))) := by
  simp only [freshWitness, Truth, finiteThresholdBits, freshEndpoints, pairEndpoints, AnchorWitness]
  constructor
  · rintro ⟨ha, hp⟩
    exact ⟨fun i => of_decide_eq_true (ha i), fun i j hij =>
      le_of_not_gt (of_decide_eq_false (hp ⟨(i, j), hij⟩))⟩
  · rintro ⟨ha, hp⟩
    exact ⟨fun i => decide_eq_true (ha i), fun p =>
      decide_eq_false (not_lt.mpr (hp p.val.1 p.val.2 p.property))⟩

omit [Fintype U] [DecidableEq U] in
theorem freshLabel_finite (A : KGraph (r + 3) (FreshVertex q U))
    (G : KGraph (r + 3) (Fin N)) (θ : ℝ) (f : FreshVertex q U → Fin N) (u : U) :
    freshLabel (finiteThresholdBits A (freshEndpoints q) G θ f) u =
      anchorLabel G θ (fun i => f (Sum.inl (Sum.inl i))) (f (Sum.inr u)) := by
  change firstLow (fun i => decide (normalizedPairDegree G
    (f (Sum.inl (Sum.inl i))) (f (Sum.inr u)) < θ) = true) = _
  have he := firstLow_congr (q := q) (P := fun i => decide (normalizedPairDegree G
    (f (Sum.inl (Sum.inl i))) (f (Sum.inr u)) < θ) = true)
    (Q := fun i => normalizedPairDegree G (f (Sum.inl (Sum.inl i))) (f (Sum.inr u)) < θ)
    (fun _ => ⟨of_decide_eq_true, decide_eq_true⟩)
  exact he

theorem firstLow_sameRoot_root (perm : Equiv.Perm (Fin q)) (c : Fin q) :
    firstLow (fun i => SameRoot (Sum.inr (perm i)) (Sum.inr c)) = some (perm.symm c) := by
  apply firstLow_unique
  intro i
  simp only [SameRoot, Sum.inr.injEq]
  constructor
  · rintro ⟨d, hid, hcd⟩
    exact perm.injective (hid.trans (hcd.symm.trans (perm.apply_symm_apply c).symm))
  · intro hi
    subst i
    exact ⟨c, perm.apply_symm_apply c, rfl⟩

theorem firstLow_sameRoot_data (perm : Equiv.Perm (Fin q)) :
    firstLow (fun i => SameRoot (Sum.inr (perm i)) (Sum.inl ())) = none := by
  trans firstLow (fun _ : Fin q => False)
  · apply firstLow_congr
    intro i
    simp [SameRoot]
  · exact firstLow_false

end SingletonTransfer.Structure.AnchorWitnessSampling
