module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Disjoint
public import Mathlib.Tactic.Ring

/-!
# Bounded witnesses for the absence of a small transversal

At each node of a search tree choose a set missed by the deleted vertices, and
branch on its vertices.  This finite argument bounds the union of all witnesses
by `h * ∑ j ≤ q, h^j`.  Empty members and `h = 0` are included.
-/

@[expose] public section

namespace SingletonTransfer.BoundedTransversal

open scoped BigOperators

universe u
variable {V : Type u} [DecidableEq V]

/-- Every set of at most `q` vertices misses a member of the family. -/
def NoTransversal (E : Finset (Finset V)) (q : ℕ) : Prop :=
  ∀ R : Finset V, R.card ≤ q → ∃ e ∈ E, Disjoint e R

/-- The number of vertices exposed by a branching tree of depth `q`. -/
def branchBound (h : ℕ) : ℕ → ℕ
  | 0 => h
  | q + 1 => h + h * branchBound h q

theorem branchBound_eq (h q : ℕ) :
    branchBound h q = h * ∑ j ∈ Finset.range (q + 1), h ^ j := by
  induction q with
  | zero => simp [branchBound]
  | succ q ih =>
    have hs : (∑ j ∈ Finset.range (q + 1), h ^ (j + 1)) =
        (∑ j ∈ Finset.range (q + 1), h ^ j) * h := by
      simpa only [pow_succ] using
        (Finset.sum_mul (Finset.range (q + 1)) (fun j => h ^ j) h).symm
    rw [branchBound, ih]
    conv_rhs => rw [Finset.sum_range_succ']
    rw [hs]
    simp only [pow_zero]
    ring

theorem NoTransversal.filter_notMem {E : Finset (Finset V)} {q : ℕ}
    (hE : NoTransversal E (q + 1)) (x : V) :
    NoTransversal (E.filter (fun e => x ∉ e)) q := by
  intro R hR
  have hcard : (insert x R).card ≤ q + 1 :=
    (Finset.card_insert_le x R).trans (Nat.add_le_add_right hR 1)
  obtain ⟨e, he, hdis⟩ := hE (insert x R) hcard
  obtain ⟨hx, hdis⟩ := Finset.disjoint_insert_right.mp hdis
  exact ⟨e, Finset.mem_filter.mpr ⟨he, hx⟩, hdis⟩

/-- A small vertex set retains a witness against every possible deletion. -/
theorem exists_bounded_witness_aux (h q : ℕ) (E : Finset (Finset V))
    (hsize : ∀ e ∈ E, e.card ≤ h) (hE : NoTransversal E q) :
    ∃ B : Finset V, B ⊆ E.biUnion id ∧ B.card ≤ branchBound h q ∧
      ∀ R : Finset V, R.card ≤ q → ∃ e ∈ E, e ⊆ B ∧ Disjoint e R := by
  induction q generalizing E with
  | zero =>
    obtain ⟨e, he, _⟩ := hE ∅ (by simp)
    refine ⟨e, ?_, hsize e he, ?_⟩
    · intro x hx
      exact Finset.mem_biUnion.mpr ⟨e, he, hx⟩
    · intro R hR
      have hR0 : R = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hR)
      exact ⟨e, he, Finset.Subset.refl e, by simp [hR0]⟩
  | succ q ih =>
    obtain ⟨e₀, he₀, _⟩ := hE ∅ (by simp)
    have haux (x : e₀) : ∃ B : Finset V,
        B ⊆ (E.filter (fun e => x.val ∉ e)).biUnion id ∧
        B.card ≤ branchBound h q ∧
        ∀ R : Finset V, R.card ≤ q →
          ∃ e ∈ E.filter (fun e => x.val ∉ e), e ⊆ B ∧ Disjoint e R :=
      ih _ (fun e he => hsize e (Finset.mem_filter.mp he).1)
        (hE.filter_notMem x.val)
    choose B hBsub hBcard hBmiss using haux
    let U : Finset V := e₀ ∪ e₀.attach.biUnion B
    refine ⟨U, ?_, ?_, ?_⟩
    · intro v hv
      rcases Finset.mem_union.mp hv with hv | hv
      · exact Finset.mem_biUnion.mpr ⟨e₀, he₀, hv⟩
      · obtain ⟨x, hx, hv⟩ := Finset.mem_biUnion.mp hv
        obtain ⟨e, he, hv⟩ := Finset.mem_biUnion.mp (hBsub x hv)
        exact Finset.mem_biUnion.mpr ⟨e, (Finset.mem_filter.mp he).1, hv⟩
    · calc
        U.card ≤ e₀.card + (e₀.attach.biUnion B).card := Finset.card_union_le _ _
        _ ≤ e₀.card + ∑ x ∈ e₀.attach, (B x).card :=
          Nat.add_le_add_left Finset.card_biUnion_le _
        _ ≤ e₀.card + ∑ _x ∈ e₀.attach, branchBound h q :=
          Nat.add_le_add_left (Finset.sum_le_sum fun x _ => hBcard x) _
        _ = e₀.card + e₀.card * branchBound h q := by simp
        _ ≤ h + h * branchBound h q :=
          Nat.add_le_add (hsize e₀ he₀) (Nat.mul_le_mul_right _ (hsize e₀ he₀))
        _ = branchBound h (q + 1) := rfl
    · intro R hR
      by_cases hdis : Disjoint e₀ R
      · exact ⟨e₀, he₀, Finset.subset_union_left, hdis⟩
      · obtain ⟨x, hxe, hxR⟩ := Finset.not_disjoint_iff.mp hdis
        have herase : (R.erase x).card ≤ q := by
          have hc := Finset.card_erase_add_one hxR
          omega
        obtain ⟨e, he, hes, heR⟩ := hBmiss ⟨x, hxe⟩ (R.erase x) herase
        obtain ⟨heE, hxe'⟩ := Finset.mem_filter.mp he
        refine ⟨e, heE, ?_, ?_⟩
        · intro v hv
          apply Finset.mem_union_right
          exact Finset.mem_biUnion.mpr ⟨⟨x, hxe⟩, Finset.mem_attach _ _, hes hv⟩
        · apply Finset.disjoint_left.mpr
          intro v hve hvR
          have hvx : v ≠ x := fun hh => hxe' (hh ▸ hve)
          exact Finset.disjoint_left.mp heR hve (Finset.mem_erase.mpr ⟨hvx, hvR⟩)

/-- The closed-form witness bound from the manuscript. -/
theorem exists_bounded_witness (h q : ℕ) (E : Finset (Finset V))
    (hsize : ∀ e ∈ E, e.card ≤ h) (hE : NoTransversal E q) :
    ∃ B : Finset V, B ⊆ E.biUnion id ∧
      B.card ≤ h * ∑ j ∈ Finset.range (q + 1), h ^ j ∧
      ∀ R : Finset V, R.card ≤ q → ∃ e ∈ E, e ⊆ B ∧ Disjoint e R := by
  simpa only [branchBound_eq] using exists_bounded_witness_aux h q E hsize hE

/-- Equivalently, a bounded union of selected members still has no small
transversal. The selected family is an actual subfamily of the input. -/
theorem exists_bounded_subfamily (h q : ℕ) (E : Finset (Finset V))
    (hsize : ∀ e ∈ E, e.card ≤ h) (hE : NoTransversal E q) :
    ∃ F ⊆ E, NoTransversal F q ∧
      (F.biUnion id).card ≤ h * ∑ j ∈ Finset.range (q + 1), h ^ j := by
  obtain ⟨B, hBsub, hBcard, hBmiss⟩ := exists_bounded_witness h q E hsize hE
  let F := E.filter (fun e => e ⊆ B)
  refine ⟨F, Finset.filter_subset _ _, ?_, ?_⟩
  · intro R hR
    obtain ⟨e, he, hes, heR⟩ := hBmiss R hR
    exact ⟨e, Finset.mem_filter.mpr ⟨he, hes⟩, heR⟩
  · apply (Finset.card_le_card ?_).trans hBcard
    intro x hx
    obtain ⟨e, he, hx⟩ := Finset.mem_biUnion.mp hx
    exact (Finset.mem_filter.mp he).2 hx

end SingletonTransfer.BoundedTransversal
