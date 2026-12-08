module

public import SingletonTransfer.Palette.OptimalSupport
public import SingletonTransfer.Palette.CoordinateDegreeSections

/-!
# Exact finite row-energy increment for an uncovered-pair merge

Two vertices that occur in no common allowed tuple may have their masses
merged in either direction.  Choosing the retained endpoint proportionally
to its old mass preserves the expected polynomial density.  The expected
square of the actual conditional degree increases by an explicit nonnegative
sum of squared differences between the two endpoint degree rows.

These are finite identities on the original relation.  No limiting kernel,
spectral decomposition, or partition conclusion is supplied as a premise.
-/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette.FiniteMerge

open scoped BigOperators
attribute [local instance] Classical.propDecidable

universe u
variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

def UncoveredPair (P : Palette k V) (u v : V) : Prop :=
  ∀ t ∈ P.tuples, ¬ ((∃ i, t i = u) ∧ ∃ j, t j = v)

omit [Fintype V] [DecidableEq V] in
theorem UncoveredPair.symm {P : Palette k V} {u v : V} (h : UncoveredPair P u v) :
    UncoveredPair P v u := by
  intro t ht hh
  exact h t ht hh.symm

def sectionPalette (P : Palette (k + 1) V) (s : Fin (k + 1)) (x : V) : Palette k V :=
  ⟨Finset.univ.filter (fun t => Fin.insertNth (α := fun _ => V) s x t ∈ P.tuples)⟩

theorem mem_sectionPalette (P : Palette (k + 1) V) (s : Fin (k + 1)) (x : V)
    (t : Fin k → V) : t ∈ (sectionPalette P s x).tuples ↔ Fin.insertNth (α := fun _ => V) s x t ∈ P.tuples := by
  simp only [sectionPalette, Finset.mem_filter, Finset.mem_univ, true_and]

theorem sectionPalette_rainbow (P : Palette (k + 1) V) (hP : P.Rainbow)
    (s : Fin (k + 1)) (x : V) : (sectionPalette P s x).Rainbow := by
  intro t ht i j hij
  have hf := hP _ ((mem_sectionPalette P s x t).mp ht)
  apply Fin.succAbove_right_injective (p := s)
  apply hf
  simpa only [Fin.insertNth_apply_succAbove] using hij

theorem UncoveredPair.section {P : Palette (k + 1) V} {u v : V}
    (h : UncoveredPair P u v) (s : Fin (k + 1)) (x : V) :
    UncoveredPair (sectionPalette P s x) u v := by
  intro t ht hh
  obtain ⟨⟨i, hi⟩, ⟨j, hj⟩⟩ := hh
  exact h _ ((mem_sectionPalette P s x t).mp ht)
    ⟨⟨s.succAbove i, by simpa only [Fin.insertNth_apply_succAbove] using hi⟩,
      ⟨s.succAbove j, by simpa only [Fin.insertNth_apply_succAbove] using hj⟩⟩

theorem weightedValue_sectionPalette (P : Palette (k + 1) V) (w : V → ℝ)
    (s : Fin (k + 1)) (x : V) :
    weightedValue (sectionPalette P s x) w = conditionalDegree P w s x := by
  rw [conditionalDegree_eq_section]
  simp only [weightedValue, sectionPalette, Finset.sum_filter]
  congr 1
  funext t
  by_cases ht : Fin.insertNth (α := fun _ => V) s x t ∈ P.tuples <;> simp [ht]

omit [Fintype V] [DecidableEq V] in
theorem density_merge_identity (P : Palette k V) (hP : P.Rainbow) (w : V → ℝ)
    {u v : V} (huv : u ≠ v) (hzero : UncoveredPair P u v) :
    (w u + w v) * weightedValue P w =
      w u * weightedValue P (mergeWeight w u v) +
        w v * weightedValue P (mergeWeight w v u) := by
  simp only [weightedValue, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun t ht => tuple_merge_identity w huv t (hP t ht) (hzero t ht)

theorem conditionalDegree_merge_identity (P : Palette (k + 1) V) (hP : P.Rainbow)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) (hzero : UncoveredPair P u v)
    (s : Fin (k + 1)) (x : V) :
    (w u + w v) * conditionalDegree P w s x =
      w u * conditionalDegree P (mergeWeight w u v) s x +
        w v * conditionalDegree P (mergeWeight w v u) s x := by
  simpa only [weightedValue_sectionPalette] using density_merge_identity
    (sectionPalette P s x) (sectionPalette_rainbow P hP s x) w huv (hzero.section s x)

/-- An endpoint's conditional degree does not use either transferred mass. -/
theorem conditionalDegree_congr_endpoint (P : Palette (k + 1) V) (hP : P.Rainbow)
    {u v : V} (hzero : UncoveredPair P u v) (w w' : V → ℝ)
    (hweights : ∀ x, x ≠ u → x ≠ v → w' x = w x) (s : Fin (k + 1)) :
    conditionalDegree P w' s u = conditionalDegree P w s u := by
  rw [conditionalDegree_eq_section, conditionalDegree_eq_section]
  apply Finset.sum_congr rfl
  intro t _
  by_cases ht : Fin.insertNth (α := fun _ => V) s u t ∈ P.tuples
  · simp only [ite_eq_left ht]
    apply Finset.prod_congr rfl
    intro i _
    have hiu : t i ≠ u := by
      intro hi
      have he : Fin.insertNth (α := fun _ => V) s u t (s.succAbove i) =
          Fin.insertNth (α := fun _ => V) s u t s := by
        simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using hi
      exact Fin.succAbove_ne s i (hP _ ht he)
    have hiv : t i ≠ v := by
      intro hi
      exact hzero _ ht ⟨⟨s, Fin.insertNth_apply_same (α := fun _ => V) s u t⟩,
        ⟨s.succAbove i, by simpa only [Fin.insertNth_apply_succAbove] using hi⟩⟩
    exact hweights (t i) hiu hiv
  · simp only [ite_eq_right ht]

theorem conditionalDegree_merge_left (P : Palette (k + 1) V) (hP : P.Rainbow)
    {u v : V} (hzero : UncoveredPair P u v) (w : V → ℝ) (s : Fin (k + 1)) :
    conditionalDegree P (mergeWeight w u v) s u = conditionalDegree P w s u :=
  conditionalDegree_congr_endpoint P hP hzero w _
    (fun _ hx hy => mergeWeight_other w hx hy) s

theorem conditionalDegree_merge_right (P : Palette (k + 1) V) (hP : P.Rainbow)
    {u v : V} (hzero : UncoveredPair P u v) (w : V → ℝ) (s : Fin (k + 1)) :
    conditionalDegree P (mergeWeight w u v) s v = conditionalDegree P w s v :=
  conditionalDegree_congr_endpoint P hP hzero.symm w _
    (fun _ hx hy => mergeWeight_other w hy hx) s

def rowSquareEnergy (P : Palette k V) (w : V → ℝ) (s : Fin k) : ℝ :=
  ∑ x, w x * (conditionalDegree P w s x) ^ 2

def mergeRowSpread (P : Palette k V) (w : V → ℝ) (s : Fin k) (u v : V) : ℝ :=
  ∑ x, w x * (conditionalDegree P (mergeWeight w u v) s x -
    conditionalDegree P (mergeWeight w v u) s x) ^ 2

omit [DecidableEq V] in
theorem mergeRowSpread_nonneg (P : Palette k V) {w : V → ℝ}
    (hw : ∀ x, 0 ≤ w x) (s : Fin k) (u v : V) : 0 ≤ mergeRowSpread P w s u v :=
  Finset.sum_nonneg fun x _ => mul_nonneg (hw x) (sq_nonneg _)

private theorem scalar_energy_identity (a b L R M : ℝ)
    (h : (a + b) * M = a * L + b * R) :
    (a + b) * (a * L ^ 2 + b * R ^ 2 - (a + b) * M ^ 2) = a * b * (L - R) ^ 2 := by
  have hs := congrArg (fun z : ℝ => z ^ 2) h
  nlinarith only [hs]

/-- An exact polynomial identity before dividing by the total merged mass. -/
theorem rowSquareEnergy_merge_identity (P : Palette (k + 1) V) (hP : P.Rainbow)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) (hzero : UncoveredPair P u v)
    (s : Fin (k + 1)) :
    (w u + w v) *
      (w u * rowSquareEnergy P (mergeWeight w u v) s +
        w v * rowSquareEnergy P (mergeWeight w v u) s -
        (w u + w v) * rowSquareEnergy P w s) =
      w u * w v * mergeRowSpread P w s u v := by
  have hpoint (x : V) :
      (w u + w v) *
        (w u * (mergeWeight w u v x * (conditionalDegree P (mergeWeight w u v) s x)^2) +
          w v * (mergeWeight w v u x * (conditionalDegree P (mergeWeight w v u) s x)^2) -
          (w u + w v) * (w x * (conditionalDegree P w s x)^2)) =
      w u * w v * (w x * (conditionalDegree P (mergeWeight w u v) s x -
        conditionalDegree P (mergeWeight w v u) s x)^2) := by
    by_cases hxu : x = u
    · subst x
      rw [mergeWeight_left, mergeWeight_right w huv.symm,
        conditionalDegree_merge_left P hP hzero, conditionalDegree_merge_right P hP hzero.symm]
      ring
    by_cases hxv : x = v
    · subst x
      rw [mergeWeight_right w huv, mergeWeight_left,
        conditionalDegree_merge_right P hP hzero, conditionalDegree_merge_left P hP hzero.symm]
      ring
    rw [mergeWeight_other w hxu hxv, mergeWeight_other w hxv hxu]
    have h := scalar_energy_identity (w u) (w v)
      (conditionalDegree P (mergeWeight w u v) s x)
      (conditionalDegree P (mergeWeight w v u) s x)
      (conditionalDegree P w s x)
      (conditionalDegree_merge_identity P hP w huv hzero s x)
    calc
      _ = w x * ((w u + w v) *
          (w u * (conditionalDegree P (mergeWeight w u v) s x)^2 +
            w v * (conditionalDegree P (mergeWeight w v u) s x)^2 -
            (w u + w v) * (conditionalDegree P w s x)^2)) := by ring
      _ = _ := by rw [h]; ring
  calc
    _ = ∑ x, (w u + w v) *
        (w u * (mergeWeight w u v x * (conditionalDegree P (mergeWeight w u v) s x)^2) +
          w v * (mergeWeight w v u x * (conditionalDegree P (mergeWeight w v u) s x)^2) -
          (w u + w v) * (w x * (conditionalDegree P w s x)^2)) := by
      simp only [rowSquareEnergy, Finset.mul_sum, mul_add, mul_sub,
        Finset.sum_add_distrib, Finset.sum_sub_distrib]
    _ = ∑ x, w u * w v * (w x * (conditionalDegree P (mergeWeight w u v) s x -
        conditionalDegree P (mergeWeight w v u) s x)^2) := Finset.sum_congr rfl fun x _ => hpoint x
    _ = _ := by rw [mergeRowSpread, Finset.mul_sum]

/-- The actual two-outcome expected degree energy equals the original energy
plus its exact squared-row increment. -/
theorem expected_rowSquareEnergy_merge (P : Palette (k + 1) V) (hP : P.Rainbow)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) (hzero : UncoveredPair P u v)
    (hc : w u + w v ≠ 0) (s : Fin (k + 1)) :
    w u / (w u + w v) * rowSquareEnergy P (mergeWeight w u v) s +
      w v / (w u + w v) * rowSquareEnergy P (mergeWeight w v u) s =
    rowSquareEnergy P w s + w u * w v / (w u + w v)^2 * mergeRowSpread P w s u v := by
  have h := rowSquareEnergy_merge_identity P hP w huv hzero s
  field_simp
  nlinarith only [h]

omit [Fintype V] [DecidableEq V] in
theorem expected_density_merge (P : Palette k V) (hP : P.Rainbow)
    (w : V → ℝ) {u v : V} (huv : u ≠ v) (hzero : UncoveredPair P u v)
    (hc : w u + w v ≠ 0) :
    w u / (w u + w v) * weightedValue P (mergeWeight w u v) +
      w v / (w u + w v) * weightedValue P (mergeWeight w v u) = weightedValue P w := by
  have h := density_merge_identity P hP w huv hzero
  field_simp
  nlinarith only [h]

end SingletonTransfer.Palette.FiniteMerge
