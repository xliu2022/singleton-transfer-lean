module

public import SingletonTransfer.Density.SamplingCounting
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Tactic.FieldSimp

/-! Splitting off two independent sample coordinates and counting collisions. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.SamplingProbability

universe u v

variable {ι : Type u} {V : Type v} [DecidableEq ι]

def Rest (i j : ι) := {k : ι // k ≠ i ∧ k ≠ j}

instance (i j : ι) [Fintype ι] : Fintype (Rest i j) :=
  inferInstanceAs (Fintype {k : ι // k ≠ i ∧ k ≠ j})

instance (i j : ι) : DecidableEq (Rest i j) :=
  inferInstanceAs (DecidableEq {k : ι // k ≠ i ∧ k ≠ j})

/-- A function consists of its values at two distinct indices and its restriction elsewhere. -/
def splitPair {i j : ι} (hij : i ≠ j) :
    (ι → V) ≃ (V × V) × (Rest i j → V) where
  toFun f := ((f i, f j), fun k => f k.val)
  invFun p k := if hki : k = i then p.1.1 else if hkj : k = j then p.1.2
    else p.2 ⟨k, hki, hkj⟩
  left_inv := by
    intro f
    funext k
    dsimp only
    split_ifs with hki hkj
    · subst k
      rfl
    · subst k
      rfl
    · rfl
  right_inv := by
    intro p
    apply Prod.ext
    · apply Prod.ext
      · simp
      · simp [hij.symm]
    · funext k
      simp [k.property.1, k.property.2]
      rfl

@[simp] theorem splitPair_first {i j : ι} (hij : i ≠ j) (f : ι → V) :
    (splitPair hij f).1.1 = f i := rfl

@[simp] theorem splitPair_second {i j : ι} (hij : i ≠ j) (f : ι → V) :
    (splitPair hij f).1.2 = f j := rfl

@[simp] theorem splitPair_rest {i j : ι} (hij : i ≠ j) (f : ι → V) (k : Rest i j) :
    (splitPair hij f).2 k = f k.val := rfl

@[simp] theorem splitPair_symm_first {i j : ι} (hij : i ≠ j)
    (p : (V × V) × (Rest i j → V)) : (splitPair hij).symm p i = p.1.1 := by
  simp [splitPair]

@[simp] theorem splitPair_symm_second {i j : ι} (hij : i ≠ j)
    (p : (V × V) × (Rest i j → V)) : (splitPair hij).symm p j = p.1.2 := by
  simp [splitPair, hij.symm]

@[simp] theorem splitPair_symm_rest {i j : ι} (hij : i ≠ j)
    (p : (V × V) × (Rest i j → V)) (k : Rest i j) :
    (splitPair hij).symm p k.val = p.2 k := by
  simp [splitPair, k.property.1, k.property.2]
  rfl

theorem rest_card [Fintype ι] {i j : ι} (hij : i ≠ j) :
    Fintype.card (Rest i j) = Fintype.card ι - 2 := by
  change Fintype.card {k : ι // k ≠ i ∧ k ≠ j} = _
  rw [Fintype.card_subtype]
  have hfilter : (Finset.univ.filter (fun k => k ≠ i ∧ k ≠ j)) =
      (Finset.univ : Finset ι) \ {i,j} := by
    ext k
    simp
  rw [hfilter, Finset.card_sdiff_of_subset (Finset.subset_univ _),
    Finset.card_pair hij, Finset.card_univ]

/-- Restricting the sample indices cannot increase a hit count. -/
theorem rest_count_le [Fintype ι] (i j : ι) (f : ι → V)
    (P : V → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun k : Rest i j => P (f k.val))).card ≤
      (Finset.univ.filter (fun k : ι => P (f k))).card := by
  apply Finset.card_le_card_of_injOn Subtype.val
  · intro k hk
    simpa using (Finset.mem_filter.mp hk).2
  · intro k _ l _ hkl
    exact Subtype.ext hkl

theorem finiteProb_collision [Fintype ι] [Fintype V] [DecidableEq V] [Nonempty V]
    {i j : ι} (hij : i ≠ j) :
    finiteProb (fun f : ι → V => f i = f j) = 1 / Fintype.card V := by
  let R := Rest i j → V
  have heq := finiteProb_equiv (splitPair (V := V) hij)
    (fun p : (V × V) × R => p.1.1 = p.1.2)
  change finiteProb (fun f : ι → V => f i = f j) =
    finiteProb (fun p : (V × V) × R => p.1.1 = p.1.2) at heq
  rw [heq]
  have hcount : (Finset.univ.filter (fun p : (V × V) × R => p.1.1 = p.1.2)).card =
      Fintype.card (V × R) := by
    rw [← Finset.card_univ (α := V × R)]
    apply Finset.card_bij (fun p _ => (p.1.1, p.2))
    · intro p hp
      exact Finset.mem_univ _
    · intro p hp q hq he
      have hp' := (Finset.mem_filter.mp hp).2
      have hq' := (Finset.mem_filter.mp hq).2
      have hfirst := congrArg Prod.fst he
      have hrest := congrArg Prod.snd he
      exact Prod.ext (Prod.ext hfirst (hp'.symm.trans (hfirst.trans hq'))) hrest
    · intro p hp
      exact ⟨((p.1,p.1),p.2), by simp, rfl⟩
  have hv : (Fintype.card V : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  have hr : (Fintype.card R : ℝ) ≠ 0 :=
    ne_of_gt (Nat.cast_pos.mpr Fintype.card_pos)
  unfold finiteProb
  rw [hcount]
  simp only [Fintype.card_prod, Nat.cast_mul]
  field_simp

end SingletonTransfer.SamplingProbability
