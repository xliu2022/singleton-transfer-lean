module

public import SingletonTransfer.Structure.HomProfiles
public import SingletonTransfer.Hypergraph.Relabel
public import SingletonTransfer.Palette.RootLabelling
public import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The triangular join operator on homomorphism coordinates

A root labelling of a source assigns each vertex either to data or to one of
the `q` roots.  Its admissibility tests pairs in every original source edge,
including edges that also contain data vertices.  Thus it uses the induced
two-shadow of the original graph, not the shadow of the induced root graph.

The finite polynomial operator is continuous and injective whenever the
data mass is positive.  Compactness then gives a continuous inverse on its
image.  Identifying this operator with measurable hypergraphon joins is a
separate sampling theorem; no such identification is assumed in this file.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Structure

open KGraph Palette WeightedKernel
open scoped BigOperators Topology

attribute [local instance] Classical.propDecidable

variable {k q : ℕ}

/-- Canonical induced tests, retaining the original label set at the full set. -/
def inducedTest (A : FiniteGraph k) (S : Finset (Fin A.1)) : FiniteGraph k :=
  if S = Finset.univ then A else
    ⟨S.card, (A.2.induce S).relabel (Finset.equivFinOfCardEq rfl)⟩

@[simp] theorem inducedTest_univ (A : FiniteGraph k) :
    inducedTest A Finset.univ = A := by simp [inducedTest]

@[simp] theorem inducedTest_order (A : FiniteGraph k) (S : Finset (Fin A.1)) :
    (inducedTest A S).1 = S.card := by
  by_cases h : S = Finset.univ
  · simp [h, inducedTest]
  · simp [inducedTest, h]

def labelData {n : ℕ} (l : Fin n → Option (Fin q)) : Finset (Fin n) :=
  Finset.univ.filter (fun v => l v = none)

@[simp] theorem labelData_none (n q : ℕ) :
    labelData (fun _ : Fin n => (none : Option (Fin q))) = Finset.univ := by
  simp [labelData]

theorem labelData_card_lt {n : ℕ} (l : Fin n → Option (Fin q))
    (hl : l ≠ fun _ => none) : (labelData l).card < n := by
  have hne : labelData l ≠ Finset.univ := by
    intro he
    apply hl
    funext v
    have hv : v ∈ labelData l := he ▸ Finset.mem_univ v
    exact (Finset.mem_filter.mp hv).2
  simpa only [Finset.card_univ, Fintype.card_fin] using
    Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.subset_univ _, hne⟩)

def rootLabelWeight (b w : ℝ) : Option (Fin q) → ℝ
  | none => b
  | some _ => w

def joinLabelWeight {n : ℕ} (b w : ℝ) (l : Fin n → Option (Fin q)) : ℝ :=
  ∏ v, rootLabelWeight b w (l v)

@[simp] theorem joinLabelWeight_none (b w : ℝ) (n q : ℕ) :
    joinLabelWeight b w (fun _ : Fin n => (none : Option (Fin q))) = b ^ n := by
  simp [joinLabelWeight, rootLabelWeight]

theorem joinLabelWeight_nonneg {n : ℕ} {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (l : Fin n → Option (Fin q)) : 0 ≤ joinLabelWeight b w l := by
  apply Finset.prod_nonneg
  intro v _
  cases l v <;> assumption

theorem sum_joinLabelWeight (b w : ℝ) (n q : ℕ) :
    (∑ l : Fin n → Option (Fin q), joinLabelWeight b w l) = (b + q * w) ^ n := by
  rw [show (∑ l : Fin n → Option (Fin q), joinLabelWeight b w l) =
      (∑ v : Option (Fin q), rootLabelWeight b w v) ^ n from
    Palette.sum_tuple_weight (rootLabelWeight (q := q) b w)]
  simp [Fintype.sum_option, rootLabelWeight]

/-- A polynomial in finitely many induced-subgraph coordinates. -/
def joinProfileCoordinate (q : ℕ) (b w : ℝ) (p : HomProfile k) (A : FiniteGraph k) : ℝ :=
  ∑ l : Fin A.1 → Option (Fin q),
    if NoRepeatedRootLabels A.2.toPalette l then
      joinLabelWeight b w l * (p (inducedTest A (labelData l)) : ℝ) else 0

theorem joinProfileCoordinate_mem_Icc {b w : ℝ} (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hmass : b + q * w = 1) (p : HomProfile k) (A : FiniteGraph k) :
    joinProfileCoordinate q b w p A ∈ Set.Icc (0 : ℝ) 1 := by
  constructor
  · apply Finset.sum_nonneg
    intro l _
    split
    · exact mul_nonneg (joinLabelWeight_nonneg hb hw l) (p _).property.1
    · exact le_rfl
  · calc
      _ ≤ ∑ l : Fin A.1 → Option (Fin q), joinLabelWeight b w l := by
        apply Finset.sum_le_sum
        intro l _
        split
        · exact mul_le_of_le_one_right (joinLabelWeight_nonneg hb hw l) (p _).property.2
        · exact joinLabelWeight_nonneg hb hw l
      _ = 1 := by rw [sum_joinLabelWeight, hmass, one_pow]

theorem continuous_joinProfileCoordinate (q : ℕ) (b w : ℝ) (A : FiniteGraph k) :
    Continuous (fun p : HomProfile k => joinProfileCoordinate q b w p A) := by
  apply continuous_finsetSum
  intro l _
  by_cases h : NoRepeatedRootLabels A.2.toPalette l
  · simpa only [h, ite_true] using
      (continuous_profile_coordinate (inducedTest A (labelData l))).const_mul
        (joinLabelWeight b w l)
  · simp only [h, ite_false]
    exact continuous_const

/-- The join coordinate map on the full compact coordinate cube. -/
def joinProfile (q : ℕ) (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hmass : b + q * w = 1) (p : HomProfile k) : HomProfile k :=
  fun A => ⟨joinProfileCoordinate q b w p A,
    joinProfileCoordinate_mem_Icc hb hw hmass p A⟩

theorem continuous_joinProfile (q : ℕ) (b w : ℝ) (hb : 0 ≤ b) (hw : 0 ≤ w)
    (hmass : b + q * w = 1) : Continuous (joinProfile (k := k) q b w hb hw hmass) := by
  apply continuous_pi
  intro A
  exact (continuous_joinProfileCoordinate q b w A).subtype_mk _

theorem noRepeatedRootLabels_none (A : FiniteGraph k) (q : ℕ) :
    NoRepeatedRootLabels A.2.toPalette (fun _ => (none : Option (Fin q))) := by
  intro t ht i j r hi
  cases hi

/-- At a fixed order the difference is the positive leading coefficient times
the input difference, once all smaller coordinates agree. -/
theorem joinProfileCoordinate_sub (q : ℕ) (b w : ℝ) (p p' : HomProfile k)
    (A : FiniteGraph k)
    (hsmall : ∀ B : FiniteGraph k, B.1 < A.1 → p B = p' B) :
    joinProfileCoordinate q b w p A - joinProfileCoordinate q b w p' A =
      b ^ A.1 * ((p A : ℝ) - (p' A : ℝ)) := by
  unfold joinProfileCoordinate
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single (fun _ => none)]
  · simp only [noRepeatedRootLabels_none, ite_true, joinLabelWeight_none,
      labelData_none, inducedTest_univ]
    ring
  · intro l _ hl
    have h := hsmall (inducedTest A (labelData l))
      (by simpa only [inducedTest_order] using labelData_card_lt l hl)
    simp only [h, sub_self]
  · intro h
    exact (h (Finset.mem_univ _)).elim

/-- Positive data mass makes the join map injective by induction on source order. -/
theorem joinProfile_injective (q : ℕ) (b w : ℝ) (hb : 0 < b) (hw : 0 ≤ w)
    (hmass : b + q * w = 1) :
    Function.Injective (joinProfile (k := k) q b w hb.le hw hmass) := by
  intro p p' he
  have hall : ∀ n : ℕ, ∀ A : FiniteGraph k, A.1 = n → p A = p' A := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hA
      have hsmall : ∀ B : FiniteGraph k, B.1 < A.1 → p B = p' B := by
        intro B hB
        exact ih B.1 (hA ▸ hB) B rfl
      have hcoord := congrArg (fun f : HomProfile k => (f A : ℝ)) he
      change joinProfileCoordinate q b w p A = joinProfileCoordinate q b w p' A at hcoord
      have h := joinProfileCoordinate_sub q b w p p' A hsmall
      rw [hcoord, sub_self] at h
      have hd : (p A : ℝ) - (p' A : ℝ) = 0 :=
        (mul_eq_zero.mp h.symm).resolve_left (pow_ne_zero _ hb.ne')
      exact Subtype.ext (sub_eq_zero.mp hd)
  funext A
  exact hall A.1 A rfl

/-- The inverse on the image is continuous, with no inverse theorem postulated. -/
theorem isClosedEmbedding_joinProfile (q : ℕ) (b w : ℝ) (hb : 0 < b) (hw : 0 ≤ w)
    (hmass : b + q * w = 1) :
    Topology.IsClosedEmbedding (joinProfile (k := k) q b w hb.le hw hmass) :=
  (continuous_joinProfile q b w hb.le hw hmass).isClosedEmbedding
    (joinProfile_injective q b w hb hw hmass)

end SingletonTransfer.Structure
