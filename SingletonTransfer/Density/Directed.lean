module

public import SingletonTransfer.Palette.CompletionDegree
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Tactic.Push

/-! Directed ternary minimum-codegree thresholds with actual injective forbidden copies. -/

@[expose] public section

namespace SingletonTransfer.DirectedDensity

open Palette

universe u v
variable {ι : Type u} {C : ι → Type v}

def realizable (F : ∀ i, Palette 3 (C i)) (d : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : Palette 3 (Fin n),
    G.Rainbow ∧ FreeFamily F G ∧ G.HasMinCodegree (d*n)

def admissible (F : ∀ i, Palette 3 (C i)) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F d

noncomputable def density (F : ∀ i, Palette 3 (C i)) : ℝ :=
  sSup {d | admissible F d}

theorem realizable_mono {F : ∀ i, Palette 3 (C i)} {a b : ℝ}
    (ha : realizable F a) (hba : b ≤ a) : realizable F b := by
  intro N
  obtain ⟨n,hn,G,hrainbow,hfree,hG⟩ := ha N
  exact ⟨n,hn,G,hrainbow,hfree,hG.mono (mul_le_mul_of_nonneg_right hba (Nat.cast_nonneg _))⟩

theorem admissible_mono {F : ∀ i, Palette 3 (C i)} {a b : ℝ}
    (ha : admissible F a) (hb : 0 ≤ b) (hba : b ≤ a) : admissible F b :=
  ⟨hb,hba.trans ha.2.1,realizable_mono ha.2.2 hba⟩

theorem realizable_zero {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) : realizable F 0 := by
  intro N
  refine ⟨N,le_rfl,Palette.empty 3 (Fin N),rainbow_empty,fun i => empty_free (hF i) _,?_⟩
  simpa only [zero_mul] using hasMinCodegree_zero (Palette.empty 3 (Fin N))

theorem admissible_zero {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) : admissible F 0 :=
  ⟨le_rfl,zero_le_one,realizable_zero hF⟩

theorem admissible_bddAbove (F : ∀ i, Palette 3 (C i)) : BddAbove {d | admissible F d} :=
  ⟨1,fun _ hd => hd.2.1⟩

theorem admissible_nonempty {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) : {d | admissible F d}.Nonempty :=
  ⟨0,admissible_zero hF⟩

theorem le_density {F : ∀ i, Palette 3 (C i)} {d : ℝ} (hd : admissible F d) :
    d ≤ density F := le_csSup (admissible_bddAbove F) hd

theorem density_nonneg {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) : 0 ≤ density F := le_density (admissible_zero hF)

theorem density_le_one {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) : density F ≤ 1 :=
  csSup_le (admissible_nonempty hF) (fun _ ha => ha.2.1)

theorem density_le {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ}
    (h : ∀ a, admissible F a → a ≤ d) : density F ≤ d :=
  csSup_le (admissible_nonempty hF) h

theorem exists_admissible_gt {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ} (hd : d < density F) :
    ∃ a, admissible F a ∧ d < a :=
  (lt_csSup_iff (admissible_bddAbove F) (admissible_nonempty hF)).mp hd

theorem realizable_of_lt_density {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) {d : ℝ} (hd : d < density F) : realizable F d := by
  obtain ⟨a,ha,hda⟩ := exists_admissible_gt hF hd
  exact realizable_mono ha.2.2 hda.le

theorem eventually_not_free {F : ∀ i, Palette 3 (C i)} {d : ℝ}
    (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (h : density F < d) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ G : Palette 3 (Fin n),
      G.Rainbow → G.HasMinCodegree (d*n) → ¬ FreeFamily F G := by
  have hnot : ¬ realizable F d := fun hd => (not_le_of_gt h) (le_density ⟨hd0,hd1,hd⟩)
  classical
  unfold realizable at hnot
  push Not at hnot
  obtain ⟨N,hN⟩ := hnot
  exact ⟨N,fun n hn G hR hG hfree => hN n hn G hR hfree hG⟩

end SingletonTransfer.DirectedDensity
