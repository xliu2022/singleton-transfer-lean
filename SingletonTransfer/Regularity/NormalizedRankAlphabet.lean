module

public import SingletonTransfer.Regularity.HierarchyAlphabetTransport

/-!
# Canonical unused alphabet entries without changing actual labels

A hierarchy with one unary label can be represented by an alphabet which
is one outside its actual ranks. This keeps every actual relation, source
decoder and structural condition. Consequently a finite list of active
alphabet entries determines the entire alphabet used by a size schedule.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

universe u v

attribute [local instance] Classical.propDecidable

/-- The current nontrivial entries are kept and all unused entries are one. -/
def normalizedRankAlphabet (s : ℕ) (a : ℕ → ℕ) (j : ℕ) : ℕ :=
  if j ∈ Finset.Icc 2 s then a j else 1

@[simp] theorem normalizedRankAlphabet_one (s : ℕ) (a : ℕ → ℕ) :
    normalizedRankAlphabet s a 1 = 1 := by
  simp only [normalizedRankAlphabet, Finset.mem_Icc, show ¬ 2 ≤ 1 by decide,
    false_and, ↓reduceIte]

theorem normalizedRankAlphabet_active (s : ℕ) (a : ℕ → ℕ)
    {j : ℕ} (hj : j ∈ Finset.Icc 2 s) : normalizedRankAlphabet s a j = a j := by
  simp only [normalizedRankAlphabet, hj, ↓reduceIte]

theorem normalizedRankAlphabet_outside (s : ℕ) (a : ℕ → ℕ)
    (j : ℕ) (hj : j ∉ Finset.Icc 2 s) : normalizedRankAlphabet s a j = 1 := by
  simp only [normalizedRankAlphabet, hj, ↓reduceIte]

theorem normalizedRankAlphabet_pos (s : ℕ) (a : ℕ → ℕ)
    (ha : ∀ j ∈ Finset.Icc 2 s, 0 < a j) (j : ℕ) :
    0 < normalizedRankAlphabet s a j := by
  by_cases hj : j ∈ Finset.Icc 2 s
  · rw [normalizedRankAlphabet_active s a hj]
    exact ha j hj
  · rw [normalizedRankAlphabet_outside s a j hj]
    exact Nat.zero_lt_one

theorem normalizedRankAlphabet_eq_through {s : ℕ} {a : ℕ → ℕ}
    (ha1 : a 1 = 1) : ∀ j ∈ Finset.Icc 1 s, a j = normalizedRankAlphabet s a j := by
  intro j hj
  by_cases hj1 : j = 1
  · subst j
    rw [normalizedRankAlphabet_one, ha1]
  · exact (normalizedRankAlphabet_active s a
      (Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Icc.mp hj).1; omega,
        (Finset.mem_Icc.mp hj).2⟩)).symm

variable {I : Type u} [Fintype I] {V : I → Type v}
  {r s : ℕ} {a b : ℕ → ℕ}

/-- Exactly the same labels with a finite, canonical alphabet description. -/
def Labeling.normalizeRankAlphabet (P : Labeling V s a) (ha1 : a 1 = 1) :
    Labeling V s (normalizedRankAlphabet s a) :=
  P.changeAlphabet (normalizedRankAlphabet_eq_through ha1)

@[simp] theorem Labeling.label_normalizeRankAlphabet_val (P : Labeling V s a)
    (ha1 : a 1 = 1) (X : ↥(PartiteComplex.completeFaces (I := I) s))
    (x : LocalVertices V X.val) :
    ((P.normalizeRankAlphabet ha1).label X x).val = (P.label X x).val := rfl

/-- A decoder taking the original top label reads exactly the same value
after the canonical alphabet change. -/
theorem Labeling.topLabel_normalizeRankAlphabet (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (e : Face (r + 1) I) (x : LocalVertices V e.val) :
    Fin.cast ((normalizedRankAlphabet_eq_through (s := r + 1) ha1 (r + 1)
      (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm)
      ((P.normalizeRankAlphabet ha1).topLabel e x) = P.topLabel e x := by
  apply Fin.ext
  rfl

theorem Labeling.normalizeRankAlphabet_unary_refines
    {P : Labeling V (r + 1) a} {R : Labeling V 1 b}
    (hP : (P.truncate (by omega : 1 ≤ r + 1)).Refines R) (ha1 : a 1 = 1) :
    ((P.normalizeRankAlphabet ha1).truncate (by omega : 1 ≤ r + 1)).Refines R := by
  unfold Labeling.normalizeRankAlphabet
  rw [Labeling.changeAlphabet_truncate]
  exact (Labeling.changeAlphabet_refines _ _).trans hP

variable [∀ i, Fintype (V i)]

theorem BalancedProfiles.normalizeRankAlphabet {P : Labeling V s a}
    {σ : ℝ} (hP : BalancedProfiles P σ) (ha1 : a 1 = 1) :
    BalancedProfiles (P.normalizeRankAlphabet ha1) σ :=
  hP.changeAlphabet (normalizedRankAlphabet_eq_through ha1)

theorem RegularCells.normalizeRankAlphabet {P : Labeling V s a}
    {q : Finset I → ℕ} {δ : ℕ → ℝ} (hP : RegularCells P q δ) (ha1 : a 1 = 1) :
    RegularCells (P.normalizeRankAlphabet ha1) q δ :=
  hP.changeAlphabet (normalizedRankAlphabet_eq_through ha1)

theorem EquitableCells.normalizeRankAlphabet {P : Labeling V s a}
    (hP : EquitableCells P) (ha1 : a 1 = 1) :
    EquitableCells (P.normalizeRankAlphabet ha1) :=
  hP.changeAlphabet (normalizedRankAlphabet_eq_through ha1)

theorem ApproxEquitableCells.normalizeRankAlphabet {P : Labeling V s a}
    {δ : ℕ → ℝ} (hP : ApproxEquitableCells P δ) (ha1 : a 1 = 1) :
    ApproxEquitableCells (P.normalizeRankAlphabet ha1) δ :=
  hP.changeAlphabet (normalizedRankAlphabet_eq_through ha1)

theorem Labeling.fibers_nonempty_normalizeRankAlphabet (P : Labeling V s a)
    (ha1 : a 1 = 1) (hP : ∀ p, (fiber P p).Nonempty) :
    ∀ p, (fiber (P.normalizeRankAlphabet ha1) p).Nonempty := by
  intro p'
  obtain ⟨p, rfl⟩ := (profileAlphabetEquiv (I := I)
    (normalizedRankAlphabet_eq_through (s := s) ha1)).surjective p'
  rw [Labeling.normalizeRankAlphabet, fiber_changeAlphabet]
  exact hP p

theorem Labeling.topLabel_nonempty_normalizeRankAlphabet (P : Labeling V (r + 1) a)
    (ha1 : a 1 = 1) (hP : ∀ e j, (labelCell (P.topLabel e) j).Nonempty) :
    ∀ e j, (labelCell ((P.normalizeRankAlphabet ha1).topLabel e) j).Nonempty := by
  intro e j
  let h := (normalizedRankAlphabet_eq_through (s := r + 1) ha1 (r + 1)
    (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)).symm
  obtain ⟨x, hx⟩ := hP e (Fin.cast h j)
  refine ⟨x, (mem_labelCell _ _ _).mpr ?_⟩
  apply Fin.ext
  have hx' : P.topLabel e x = Fin.cast h j :=
    (mem_labelCell (P.topLabel e) (Fin.cast h j) x).mp hx
  exact congrArg (fun z : Fin (a (r + 1)) => z.val) hx'

end SingletonTransfer.Regularity.ComplexPartition
