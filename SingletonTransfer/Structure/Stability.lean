module

public import SingletonTransfer.Structure.NearExtremal
public import SingletonTransfer.Structure.EditDistance
public import Mathlib.Data.ENat.Basic

/-!
# Stability with comparison graphs chosen at each order

The comparisons are arbitrary graphs; no freeness, near-extremality or fixed
template condition is built into the definition.  The least positive number
of comparisons is recorded in `ENat`, with infinity if no finite number works.
Finite minimization supplies actual hom-free comparison graphs for the reverse
transfer argument, together with its factor-two triangle estimate.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.KGraph

open Filter
open scoped Topology symmDiff

attribute [local instance] Classical.propDecidable

universe u v w
variable {k t : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Minimum normalized edit distance, with zero as the unused empty-family case. -/
def comparisonDistance (T : Fin t → KGraph k V) (G : KGraph k V) : ℝ :=
  if ht : 0 < t then
    Finset.univ.inf' (show (Finset.univ : Finset (Fin t)).Nonempty from
      ⟨⟨0, ht⟩, Finset.mem_univ _⟩) (fun i => editDistance G (T i))
  else 0

theorem comparisonDistance_nonneg (T : Fin t → KGraph k V) (G : KGraph k V) :
    0 ≤ comparisonDistance T G := by
  unfold comparisonDistance
  split
  · exact Finset.le_inf' _ _ fun i _ => editDistance_nonneg G (T i)
  · exact le_rfl

theorem comparisonDistance_le (T : Fin t → KGraph k V) (G : KGraph k V) (i : Fin t) :
    comparisonDistance T G ≤ editDistance G (T i) := by
  unfold comparisonDistance
  rw [dite_eq_left (show 0 < t from Nat.zero_lt_of_lt i.isLt)]
  exact Finset.inf'_le _ (Finset.mem_univ i)

theorem exists_comparisonDistance_eq (T : Fin t → KGraph k V) (G : KGraph k V)
    (ht : 0 < t) : ∃ i, comparisonDistance T G = editDistance G (T i) := by
  obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin t))
    (fun i => editDistance G (T i)) ⟨⟨0, ht⟩, Finset.mem_univ _⟩
  refine ⟨i, le_antisymm (comparisonDistance_le T G i) ?_⟩
  unfold comparisonDistance
  rw [dite_eq_left ht]
  exact Finset.le_inf' _ _ fun j hj => hmin j hj

theorem comparisonDistance_const (G H : KGraph k V) (ht : 0 < t) :
    comparisonDistance (fun _ : Fin t => H) G = editDistance G H := by
  obtain ⟨i, hi⟩ := exists_comparisonDistance_eq (fun _ : Fin t => H) G ht
  exact hi

/-- Moving the graph being compared costs at most its edit distance. -/
theorem comparisonDistance_triangle (T : Fin t → KGraph k V)
    (G H : KGraph k V) (ht : 0 < t) :
    comparisonDistance T G ≤ editDistance G H + comparisonDistance T H := by
  obtain ⟨i, hi⟩ := exists_comparisonDistance_eq T H ht
  rw [hi]
  exact (comparisonDistance_le T G i).trans (editDistance_triangle G H (T i))

theorem editDistance_empty (G : KGraph k V) : editDistance G (empty k V) = G.uniformValue := by
  obtain ⟨e, he⟩ := exists_optimal_editDistance G (empty k V)
  have hempty : (empty k V).relabel e = empty k V := by
    apply KGraph.ext
    simp [relabel, empty]
  rw [← he, hempty, uniformValue_eq]
  simp only [labeledEditDistance, editScale, edgeDisagreement, empty_edges]
  have hdiff : G.edges ∆ ∅ = G.edges := by
    ext s
    simp [Finset.mem_symmDiff]
  rw [hdiff]
  ring

variable {ι : Type v} {C : ι → Type w}

omit [Fintype V] [DecidableEq V] in
/-- The manuscript's sequence definition, with arbitrary comparison graphs at
every finite order and a strictly positive number of comparisons. -/
def StableWith (F : ∀ i, KGraph k (C i)) (t : ℕ) : Prop :=
  0 < t ∧ ∃ T : (n : ℕ) → Fin t → KGraph k (Fin n),
    ∀ (n : ℕ → ℕ) (G : (j : ℕ) → KGraph k (Fin (n j))),
      NearExtremal F n G →
        Tendsto (fun j => comparisonDistance (T (n j)) (G j)) atTop (nhds 0)

omit [Fintype V] [DecidableEq V] in
def stabilityNumber (F : ∀ i, KGraph k (C i)) : ℕ∞ :=
  if h : ∃ t, StableWith F t then (Nat.find h : ℕ∞) else ⊤

omit [Fintype V] [DecidableEq V] in
theorem not_stableWith_zero (F : ∀ i, KGraph k (C i)) : ¬ StableWith F 0 := by
  intro h
  exact Nat.not_lt_zero _ h.1

omit [Fintype V] [DecidableEq V] in
theorem stabilityNumber_eq_top_iff (F : ∀ i, KGraph k (C i)) :
    stabilityNumber F = ⊤ ↔ ¬ ∃ t, StableWith F t := by
  unfold stabilityNumber
  split <;> simp_all

omit [Fintype V] [DecidableEq V] in
theorem stabilityNumber_le_of_stableWith {F : ∀ i, KGraph k (C i)}
    (h : StableWith F t) : stabilityNumber F ≤ (t : ℕ∞) := by
  have hex : ∃ s, StableWith F s := ⟨t, h⟩
  unfold stabilityNumber
  rw [dite_eq_left hex]
  exact_mod_cast Nat.find_min' hex h

omit [Fintype V] [DecidableEq V] in
/-- Zero density always has stability number one, including empty data models. -/
theorem stableWith_one_of_density_zero (F : ∀ i, KGraph k (C i))
    (hzero : OrdinaryDensity.density F = 0) : StableWith F 1 := by
  refine ⟨by decide, ⟨fun n _ => empty k (Fin n), ?_⟩⟩
  intro n G hG
  simpa only [comparisonDistance_const _ _ (by decide : 0 < 1), editDistance_empty, hzero]
    using hG.2.2

omit [Fintype V] [DecidableEq V] in
theorem stabilityNumber_eq_one_of_density_zero (F : ∀ i, KGraph k (C i))
    (hzero : OrdinaryDensity.density F = 0) : stabilityNumber F = 1 := by
  have h := stableWith_one_of_density_zero F hzero
  have hex : ∃ s, StableWith F s := ⟨1, h⟩
  have hmin := (Nat.find_spec hex).1
  have hmax := Nat.find_min' hex h
  have he : Nat.find hex = 1 := by omega
  simp only [stabilityNumber, dite_eq_left hex, he, Nat.cast_one]

omit [Fintype V] [DecidableEq V] in
/-- Equality for every finite comparison count determines the stability number,
including infinity. -/
theorem stabilityNumber_eq_of_stableWith_iff {κ : Type*} {E : κ → Type*}
    (F : ∀ i, KGraph k (C i)) (H : ∀ i, KGraph k (E i))
    (h : ∀ t, StableWith F t ↔ StableWith H t) : stabilityNumber F = stabilityNumber H := by
  have he : (fun t => StableWith F t) = (fun t => StableWith H t) :=
    funext fun t => propext (h t)
  unfold stabilityNumber
  simp_rw [he]

omit [Fintype V] [DecidableEq V] in
/-- Choose a genuine hom-free data graph closest to an arbitrary comparison
after applying a prescribed finite lift.  The empty graph ensures nonemptiness. -/
theorem exists_closest_homFree_lift (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n N : ℕ}
    (J : KGraph k (Fin n) → KGraph k (Fin N)) (P : KGraph k (Fin N)) :
    ∃ B : KGraph k (Fin n), HomFreeFamily F B ∧
      ∀ C : KGraph k (Fin n), HomFreeFamily F C →
        editDistance (J B) P ≤ editDistance (J C) P := by
  let S : Finset (KGraph k (Fin n)) := Finset.univ.filter (HomFreeFamily F)
  have hS : S.Nonempty := ⟨empty k (Fin n),
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i => empty_homFree (hF i)⟩⟩
  obtain ⟨B, hB, hmin⟩ := Finset.exists_min_image S (fun C => editDistance (J C) P) hS
  exact ⟨B, (Finset.mem_filter.mp hB).2,
    fun C hC => hmin C (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hC⟩)⟩

omit [Fintype V] [DecidableEq V] in
def closestHomFreeLift (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n N : ℕ}
    (J : KGraph k (Fin n) → KGraph k (Fin N)) (P : KGraph k (Fin N)) :
    KGraph k (Fin n) := Classical.choose (exists_closest_homFree_lift F hF J P)

omit [Fintype V] [DecidableEq V] in
theorem closestHomFreeLift_spec (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n N : ℕ}
    (J : KGraph k (Fin n) → KGraph k (Fin N)) (P : KGraph k (Fin N)) :
    HomFreeFamily F (closestHomFreeLift F hF J P) ∧
      ∀ C : KGraph k (Fin n), HomFreeFamily F C →
        editDistance (J (closestHomFreeLift F hF J P)) P ≤ editDistance (J C) P :=
  Classical.choose_spec (exists_closest_homFree_lift F hF J P)

omit [Fintype V] [DecidableEq V] in
/-- The finite minimizer gives the exact factor-two estimate from Section 5. -/
theorem editDistance_closestHomFreeLift (F : ∀ i, KGraph k (C i))
    (hF : ∀ i, (F i).edges.Nonempty) {n N : ℕ}
    (J : KGraph k (Fin n) → KGraph k (Fin N)) (P : KGraph k (Fin N))
    (C : KGraph k (Fin n)) (hC : HomFreeFamily F C) :
    editDistance (J C) (J (closestHomFreeLift F hF J P)) ≤ 2 * editDistance (J C) P := by
  have hmin := (closestHomFreeLift_spec F hF J P).2 C hC
  have htriangle := editDistance_triangle (J C) P (J (closestHomFreeLift F hF J P))
  rw [editDistance_comm P] at htriangle
  linarith only [hmin, htriangle]

end SingletonTransfer.KGraph
