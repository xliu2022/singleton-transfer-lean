module

public import Mathlib.Combinatorics.HalesJewett
public import Mathlib.Order.PiLex
public import Mathlib.Order.Hom.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

/-!
# A finite partite Ramsey lemma for one designated face color

A partite relation assigns a value to each transversal. Its word power uses
the first coordinate with a value different from the designated color, or
that color when all coordinates have it. Combinatorial lines therefore
preserve the entire relation, including an uncolored value when the values
are optional colors. Hales--Jewett makes all designated-color transversals
in one such copy monochromatic.
-/

@[expose] public section

namespace SingletonTransfer.Ramsey

universe u v w z

/-- Hales--Jewett with a natural-number word length. -/
theorem exists_mono_line_fin (A : Type u) [Finite A] (κ : Type v) [Finite κ] :
    ∃ n : ℕ, ∀ χ : (Fin n → A) → κ,
      ∃ l : Combinatorics.Line A (Fin n), l.IsMono χ := by
  classical
  obtain ⟨I, hI, hHJ⟩ := Combinatorics.Line.exists_mono_in_high_dimension A κ
  let : Fintype I := hI
  let e := Fintype.equivFin I
  refine ⟨Fintype.card I, ?_⟩
  intro χ
  obtain ⟨l, a, ha⟩ := hHJ (fun w => χ (w ∘ e.symm))
  let l' : Combinatorics.Line A (Fin (Fintype.card I)) :=
    { idxFun := l.idxFun ∘ e.symm
      proper := by
        obtain ⟨i, hi⟩ := l.proper
        exact ⟨e i, by simpa using hi⟩ }
  refine ⟨l', a, ?_⟩
  intro x
  exact ha x

section Values

variable {C : Type u} [DecidableEq C] {n : ℕ}

/-- Read the first nondefault coordinate, retaining the default if there is none. -/
def firstNondefault (c : C) (f : Fin n → C) : C :=
  let s := Finset.univ.filter fun j => f j ≠ c
  if hs : s.Nonempty then f (s.min' hs) else c

theorem firstNondefault_const (c : C) :
    firstNondefault c (fun _ : Fin n => c) = c := by
  simp [firstNondefault]

/-- A word using only the default and one other value reads as that other
value as soon as it occurs. The statement also includes the equal-value case. -/
theorem firstNondefault_eq {c t : C} {f : Fin n → C}
    (hex : ∃ j, f j = t) (hf : ∀ j, f j = c ∨ f j = t) :
    firstNondefault c f = t := by
  dsimp only [firstNondefault]
  split_ifs with hs
  · have hne := (Finset.mem_filter.mp (Finset.min'_mem _ hs)).2
    exact (hf _).resolve_left hne
  · by_contra hct
    obtain ⟨j, hj⟩ := hex
    apply hs
    refine ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    simpa only [hj] using Ne.symm hct

end Values

section Partite

variable {I : Type u} {V : I → Type v} {C : Type w} [DecidableEq C]
variable (R : (∀ i, V i) → C) (c : C) {n : ℕ}

/-- The actual finite alphabet of transversals with the designated color. -/
abbrev MarkedTuple := {x : (∀ i, V i) // R x = c}

/-- The relation on a partite word power. For optional colors this retains
the uncolored value along every line copy as well as every genuine color. -/
def partitePowerColour (x : ∀ i, Fin n → V i) : C :=
  firstNondefault c (fun j => R (fun i => x i j))

/-- Transpose a word of designated-color transversals into one power transversal. -/
def markedWordToTuple (w : Fin n → MarkedTuple R c) : ∀ i, Fin n → V i :=
  fun i j => (w j).val i

theorem partitePowerColour_markedWord (w : Fin n → MarkedTuple R c) :
    partitePowerColour R c (markedWordToTuple R c w) = c := by
  have heq : (fun j => R (fun i => markedWordToTuple R c w i j)) =
      (fun _ : Fin n => c) := funext (fun j => (w j).property)
  unfold partitePowerColour
  rw [heq, firstNondefault_const]

/-- A combinatorial line acts on each part separately. -/
def linePartWord (l : Combinatorics.Line (MarkedTuple R c) (Fin n))
    (i : I) (v : V i) : Fin n → V i :=
  fun j => ((l.idxFun j).map (fun a => a.val i)).getD v

omit [DecidableEq C] in
theorem linePartWord_injective
    (l : Combinatorics.Line (MarkedTuple R c) (Fin n)) (i : I) :
    Function.Injective (linePartWord R c l i) := by
  intro a b hab
  obtain ⟨j, hj⟩ := l.proper
  simpa only [linePartWord, hj, Option.map_none, Option.getD_none] using congrFun hab j

def linePartEmbedding (l : Combinatorics.Line (MarkedTuple R c) (Fin n))
    (i : I) : V i ↪ (Fin n → V i) :=
  ⟨linePartWord R c l i, linePartWord_injective R c l i⟩

omit [DecidableEq C] in
theorem markedWordToTuple_line
    (l : Combinatorics.Line (MarkedTuple R c) (Fin n)) (x : MarkedTuple R c) :
    markedWordToTuple R c (l x) = (fun i => linePartWord R c l i (x.val i)) := by
  funext i j
  cases hj : l.idxFun j <;>
    simp [markedWordToTuple, linePartWord, Combinatorics.Line.coe_apply, hj]

/-- Every line copy preserves every value of the original transversal relation. -/
theorem partitePowerColour_line
    (l : Combinatorics.Line (MarkedTuple R c) (Fin n)) (x : ∀ i, V i) :
    partitePowerColour R c (fun i => linePartWord R c l i (x i)) = R x := by
  apply firstNondefault_eq
  · obtain ⟨j, hj⟩ := l.proper
    refine ⟨j, ?_⟩
    simp [linePartWord, hj]
  · intro j
    cases hj : l.idxFun j with
    | none =>
      right
      simp [linePartWord, hj]
    | some a =>
      left
      simpa only [linePartWord, hj, Option.map_some, Option.getD_some] using a.property

section Order

variable [∀ i, LinearOrder (V i)]

omit [DecidableEq C] in
theorem linePartWord_strictMono
    (l : Combinatorics.Line (MarkedTuple R c) (Fin n)) (i : I) :
    StrictMono (fun a : V i => toLex (linePartWord R c l i a)) := by
  intro a b hab
  apply Pi.toLex_strictMono
  apply lt_iff_le_not_ge.mpr
  refine ⟨?_, ?_⟩
  · intro j
    cases hj : l.idxFun j <;> simp [linePartWord, hj, hab.le]
  · intro hba
    obtain ⟨j, hj⟩ := l.proper
    apply (not_le_of_gt hab)
    simpa only [linePartWord, hj, Option.map_none, Option.getD_none] using hba j

noncomputable def linePartOrderEmbedding
    (l : Combinatorics.Line (MarkedTuple R c) (Fin n)) (i : I) :
    V i ↪o Lex (Fin n → V i) :=
  OrderEmbedding.ofStrictMono _ (linePartWord_strictMono R c l i)

end Order

variable [Fintype I] [∀ i, Fintype (V i)]
variable (κ : Type z) [Fintype κ] [Nonempty κ]

omit [DecidableEq C] in
/-- The Hales--Jewett line supplying the partite Ramsey copy. The common
word length is positive, even when no original tuple has the marked color. -/
theorem exists_partite_power_line :
    ∃ n : ℕ, 0 < n ∧ ∀ χ : (∀ i, Fin n → V i) → κ,
      ∃ l : Combinatorics.Line (MarkedTuple R c) (Fin n), ∃ a : κ,
        ∀ x : (∀ i, V i), R x = c →
          χ (fun i => linePartWord R c l i (x i)) = a := by
  classical
  obtain ⟨n, hHJ⟩ := exists_mono_line_fin (MarkedTuple R c) κ
  obtain ⟨l₀, _⟩ := hHJ (fun _ => Classical.choice inferInstance)
  obtain ⟨j, _⟩ := l₀.proper
  refine ⟨n, (Nat.zero_le j.val).trans_lt j.isLt, ?_⟩
  intro χ
  obtain ⟨l, a, ha⟩ := hHJ (fun w => χ (markedWordToTuple R c w))
  refine ⟨l, a, ?_⟩
  intro x hx
  simpa only [markedWordToTuple_line] using ha ⟨x, hx⟩

/-- A finite partite Ramsey lemma, with embeddings of the individual parts.
Every value is preserved; all marked-color transversals receive one new color. -/
theorem exists_partite_power_ramsey_embedding :
    ∃ n : ℕ, 0 < n ∧ ∀ χ : (∀ i, Fin n → V i) → κ,
      ∃ e : ∀ i, V i ↪ (Fin n → V i),
        (∀ x, partitePowerColour R c (fun i => e i (x i)) = R x) ∧
        ∃ a : κ, ∀ x, R x = c → χ (fun i => e i (x i)) = a := by
  obtain ⟨n, hn, hline⟩ := exists_partite_power_line R c κ
  refine ⟨n, hn, ?_⟩
  intro χ
  obtain ⟨l, a, ha⟩ := hline χ
  exact ⟨fun i => linePartEmbedding R c l i,
    fun x => partitePowerColour_line R c l x, a, ha⟩

variable [∀ i, LinearOrder (V i)]

/-- The ordered partite Ramsey lemma. The target parts have their
lexicographic word orders, so the line copy also preserves every vertex order. -/
theorem exists_partite_power_ramsey :
    ∃ n : ℕ, 0 < n ∧ ∀ χ : (∀ i, Lex (Fin n → V i)) → κ,
      ∃ e : ∀ i, V i ↪o Lex (Fin n → V i),
        (∀ x, partitePowerColour R c (fun i => e i (x i)) = R x) ∧
        ∃ a : κ, ∀ x, R x = c → χ (fun i => e i (x i)) = a := by
  obtain ⟨n, hn, hline⟩ := exists_partite_power_line R c κ
  refine ⟨n, hn, ?_⟩
  intro χ
  obtain ⟨l, a, ha⟩ := hline χ
  exact ⟨fun i => linePartOrderEmbedding R c l i,
    fun x => partitePowerColour_line R c l x, a, ha⟩

end Partite

end SingletonTransfer.Ramsey
