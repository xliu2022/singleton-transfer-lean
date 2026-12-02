module

public import SingletonTransfer.Regularity.HierarchyAlphabetTransport
public import SingletonTransfer.Regularity.RankSourceSuccess

/-!
# Adding one future rank alphabet without changing any actual old label

The next rank may be chosen after the complete lower geometry. Exact
alphabet transport preserves every actual old relation and a successful
regular source, including its unchanged total edit count.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.ComplexPartition

universe u v

attribute [local instance] Classical.propDecidable

/-- Replace the next unused alphabet entry, retaining all old entries. -/
def successorRankAlphabet (r : ℕ) (a : ℕ → ℕ) (M : ℕ) (j : ℕ) : ℕ :=
  if j = r + 2 then M else a j

@[simp] theorem successorRankAlphabet_top (r : ℕ) (a : ℕ → ℕ) (M : ℕ) :
    successorRankAlphabet r a M (r + 2) = M := by
  simp only [successorRankAlphabet, ↓reduceIte]

theorem successorRankAlphabet_old (r : ℕ) (a : ℕ → ℕ) (M : ℕ)
    {j : ℕ} (hj : j ≤ r + 1) : successorRankAlphabet r a M j = a j := by
  have hne : j ≠ r + 2 := by omega
  simp only [successorRankAlphabet, hne, ↓reduceIte]

@[simp] theorem successorRankAlphabet_one (r : ℕ) (a : ℕ → ℕ) (M : ℕ) :
    successorRankAlphabet r a M 1 = a 1 :=
  successorRankAlphabet_old r a M (by omega)

theorem successorRankAlphabet_eq_through (r : ℕ) (a : ℕ → ℕ) (M : ℕ) :
    ∀ j ∈ Finset.Icc 1 (r + 1), a j = successorRankAlphabet r a M j :=
  fun _ hj => (successorRankAlphabet_old r a M (Finset.mem_Icc.mp hj).2).symm

theorem successorRankAlphabet_positive (r : ℕ) (a : ℕ → ℕ) {M : ℕ} (hM : 0 < M)
    (ha : ∀ j ∈ Finset.Icc 2 (r + 1), 0 < a j) :
    ∀ j ∈ Finset.Icc 2 (r + 2), 0 < successorRankAlphabet r a M j := by
  intro j hj
  by_cases htop : j = r + 2
  · simpa only [htop, successorRankAlphabet_top] using hM
  · have hjold : j ∈ Finset.Icc 2 (r + 1) := by
      have := Finset.mem_Icc.mp hj
      exact Finset.mem_Icc.mpr ⟨this.1, by omega⟩
    rw [successorRankAlphabet_old r a M (Finset.mem_Icc.mp hjold).2]
    exact ha j hjold

theorem successorRankAlphabet_normalized (r : ℕ) (a : ℕ → ℕ) (M : ℕ)
    (ha : ∀ j, j ∉ Finset.Icc 2 (r + 1) → a j = 1) :
    ∀ j, j ∉ Finset.Icc 2 (r + 2) → successorRankAlphabet r a M j = 1 := by
  intro j hj
  have hne : j ≠ r + 2 := by
    intro h
    apply hj
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hold : j ∉ Finset.Icc 2 (r + 1) := fun h => hj
    (Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp h).1, by have := (Finset.mem_Icc.mp h).2; omega⟩)
  simp only [successorRankAlphabet, hne, ↓reduceIte, ha j hold]

variable {I : Type u} [Fintype I] {V : I → Type v} {r : ℕ} {a : ℕ → ℕ}

/-- The exact old hierarchy in the selected next-rank alphabet. -/
def Labeling.prepareSuccessor (P : Labeling V (r + 1) a) (M : ℕ) :
    Labeling V (r + 1) (successorRankAlphabet r a M) :=
  P.changeAlphabet (successorRankAlphabet_eq_through r a M)

variable [∀ i, Fintype (V i)]

theorem BalancedProfiles.prepareSuccessor {P : Labeling V (r + 1) a} {σ : ℝ}
    (h : BalancedProfiles P σ) (M : ℕ) : BalancedProfiles (P.prepareSuccessor M) σ :=
  h.changeAlphabet (successorRankAlphabet_eq_through r a M)

theorem EquitableCells.prepareSuccessor {P : Labeling V (r + 1) a}
    (h : EquitableCells P) (M : ℕ) : EquitableCells (P.prepareSuccessor M) :=
  h.changeAlphabet (successorRankAlphabet_eq_through r a M)

variable [LinearOrder I]

omit [LinearOrder I] in
theorem RegularCells.prepareSuccessor {P : Labeling V (r + 1) a}
    {q : Finset I → ℕ} {δ : ℕ → ℝ} (h : RegularCells P q δ) (M : ℕ) :
    RegularCells (P.prepareSuccessor M) q δ :=
  h.changeAlphabet (successorRankAlphabet_eq_through r a M)

/-- The actual successful source and its edit count survive the exact
transport of unused future alphabet entries. -/
theorem RankSourceSuccess.prepareSuccessor
    {P : Labeling V (r + 1) a} {c q n : ℕ} {γ ν : ℝ}
    {f : ∀ e : Face (r + 2) I, LocalVertices V e.val → Fin c}
    (h : RankSourceSuccess P f q γ ν n) (M : ℕ) :
    RankSourceSuccess (P.prepareSuccessor M) f q γ ν n := by
  obtain ⟨g, hregular, hedit⟩ := h
  refine ⟨g, ?_, hedit⟩
  intro e p hp j
  obtain ⟨p₀, rfl⟩ := (profileAlphabetEquiv (I := I)
    (successorRankAlphabet_eq_through r a M)).surjective p
  simpa only [Labeling.prepareSuccessor, relation_changeAlphabet] using
    hregular e p₀ (by
      simpa only [Labeling.prepareSuccessor, relation_changeAlphabet] using hp) j

end SingletonTransfer.Regularity.ComplexPartition
