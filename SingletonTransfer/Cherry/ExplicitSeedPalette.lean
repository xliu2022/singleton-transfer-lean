module

public import SingletonTransfer.Cherry.TernarySeedDensity
public import Mathlib.Data.Fintype.Sum

/-! The explicit palette with three F₃ data colours and `q` named roots.
Each root has weight `2/(2q+3)` and each data colour has weight `1/(2q+3)`.
Repeated roots are allowed unless all three inputs are that same root. -/

@[expose] public section

namespace SingletonTransfer.CherrySeed

open Palette WeightedKernel TestSystem Finset
open scoped BigOperators

abbrev SeedRootColor (q : ℕ) := ZMod 3 ⊕ Fin q

def seedRootLabel {q : ℕ} : SeedRootColor q → Option (Fin q) :=
  Sum.elim (fun _ => none) some

def seedDataValue {q : ℕ} : SeedRootColor q → ZMod 3 :=
  Sum.elim id (fun _ => 0)

def seedRootAllowed (q : ℕ) (t : Fin 3 → SeedRootColor q) : Prop :=
  (∀ a : Fin q, ¬ ∀ i, seedRootLabel (t i) = some a) ∧
    ((∀ i, seedRootLabel (t i) = none) → ∑ i, seedDataValue (t i) = 1)

instance (q : ℕ) (t : Fin 3 → SeedRootColor q) : Decidable (seedRootAllowed q t) := by
  unfold seedRootAllowed
  infer_instance

def explicitSeedPalette (q : ℕ) : Palette 3 (SeedRootColor q) where
  tuples := univ.filter (seedRootAllowed q)

@[simp] theorem mem_explicitSeedPalette (q : ℕ) (t : Fin 3 → SeedRootColor q) :
    t ∈ (explicitSeedPalette q).tuples ↔ seedRootAllowed q t := by
  simp only [explicitSeedPalette, mem_filter, mem_univ, true_and]

@[simp] theorem seedRootLabel_eq_some {q : ℕ} (c : SeedRootColor q) (a : Fin q) :
    seedRootLabel c = some a ↔ c = Sum.inr a := by
  cases c <;> simp [seedRootLabel]

@[simp] theorem mem_explicitSeedPalette_data (q : ℕ) (t : Fin 3 → ZMod 3) :
    (Sum.inl ∘ t) ∈ (explicitSeedPalette q).tuples ↔ t ∈ ternaryPalette.tuples := by
  simp [seedRootAllowed, seedRootLabel, seedDataValue, Function.comp_def]

theorem explicitSeedPalette_not_monochromatic (q : ℕ) (a : Fin q) :
    (fun _ : Fin 3 => Sum.inr a) ∉ (explicitSeedPalette q).tuples := by
  intro h
  exact ((mem_explicitSeedPalette q _).mp h).1 a (fun _ => rfl)

def explicitSeedRationalWeight (q : ℕ) : SeedRootColor q → ℚ :=
  Sum.elim (fun _ => 1 / (2 * (q : ℚ) + 3)) (fun _ => 2 / (2 * (q : ℚ) + 3))

noncomputable def explicitSeedWeight (q : ℕ) : SeedRootColor q → ℝ :=
  Sum.elim (fun _ => 1 / (2 * (q : ℝ) + 3)) (fun _ => 2 / (2 * (q : ℝ) + 3))

noncomputable def explicitSeedDegree (q : ℕ) : ℝ := (2 * (q : ℝ) + 1) / (2 * (q : ℝ) + 3)

theorem explicitSeedWeight_probability (q : ℕ) :
    IsProbabilityWeight (explicitSeedWeight q) := by
  have hd : (0 : ℝ) < 2 * (q : ℝ) + 3 := by positivity
  refine ⟨?_, ?_⟩
  · intro c
    cases c <;> simp only [explicitSeedWeight, Sum.elim_inl, Sum.elim_inr] <;> positivity
  · rw [Fintype.sum_sum_type]
    simp only [explicitSeedWeight, Sum.elim_inl, Sum.elim_inr, sum_const,
      card_univ, ZMod.card, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp
    ring

theorem explicitSeedDegree_le_one (q : ℕ) : explicitSeedDegree q ≤ 1 := by
  unfold explicitSeedDegree
  apply (div_le_one (by positivity : (0 : ℝ) < 2 * (q : ℝ) + 3)).mpr
  linarith

theorem explicitSeedPalette_completion_data (q : ℕ) (f : Fin 3)
    (x : OtherPositions f → ZMod 3) :
    (explicitSeedPalette q).completionSet f (Sum.inl ∘ x) =
      ({1 - ∑ i, x i} : Finset (ZMod 3)).disjSum univ := by
  classical
  ext v
  cases v with
  | inl v =>
    rw [mem_completionSet, ← completeTuple_comp, mem_explicitSeedPalette_data,
      mem_ternaryPalette, sum_completeTuple]
    simp only [inl_mem_disjSum, mem_singleton]
    exact eq_sub_iff_add_eq.symm
  | inr a =>
    simp only [inr_mem_disjSum, mem_univ, iff_true]
    rw [mem_completionSet, mem_explicitSeedPalette]
    refine ⟨?_, ?_⟩
    · intro b hb
      let j : OtherPositions f := finSuccAboveEquiv f (0 : Fin 2)
      have h := hb j.val
      simp only [completeTuple_other, Function.comp_apply, seedRootLabel, Sum.elim_inl] at h
      cases h
    · intro h
      have hf := h f
      simp only [completeTuple_free, seedRootLabel, Sum.elim_inr] at hf
      cases hf

theorem explicitSeedPalette_completion_same_root (q : ℕ) (f : Fin 3) (a : Fin q) :
    (explicitSeedPalette q).completionSet f (fun _ => Sum.inr a) =
      univ.erase (Sum.inr a) := by
  classical
  ext v
  simp only [mem_completionSet, mem_explicitSeedPalette, mem_erase, mem_univ, and_true]
  let j : OtherPositions f := finSuccAboveEquiv f (0 : Fin 2)
  constructor
  · intro h hv
    apply h.1 a
    intro i
    by_cases hi : i = f
    · subst i
      simp only [completeTuple_free, hv, seedRootLabel, Sum.elim_inr]
    · simp only [completeTuple, hi, dite_false, seedRootLabel, Sum.elim_inr]
  · intro hv
    refine ⟨?_, ?_⟩
    · intro b hb
      have hj := hb j.val
      have hf := hb f
      simp only [completeTuple_other, seedRootLabel, Sum.elim_inr, Option.some.injEq] at hj
      rw [completeTuple_free, seedRootLabel_eq_some] at hf
      exact hv (hf.trans (congrArg Sum.inr hj.symm))
    · intro h
      have hj := h j.val
      simp only [completeTuple_other, seedRootLabel, Sum.elim_inr] at hj
      cases hj

theorem explicitSeedPalette_completion_mixed (q : ℕ) (f : Fin 3)
    (x : OtherPositions f → SeedRootColor q)
    (hroot : ∃ i a, x i = Sum.inr a)
    (hmixed : ∀ a, ¬ ∀ i, x i = Sum.inr a) :
    (explicitSeedPalette q).completionSet f x = univ := by
  classical
  ext v
  simp only [mem_completionSet, mem_explicitSeedPalette, mem_univ, iff_true]
  refine ⟨?_, ?_⟩
  · intro a ha
    apply hmixed a
    intro i
    have hi := ha i.val
    simpa only [completeTuple_other, seedRootLabel_eq_some] using hi
  · intro h
    obtain ⟨i, a, hi⟩ := hroot
    have hbad := h i.val
    simp only [completeTuple_other, hi, seedRootLabel, Sum.elim_inr] at hbad
    cases hbad

theorem explicitSeedWeight_rat (q : ℕ) (c : SeedRootColor q) :
    (explicitSeedRationalWeight q c : ℝ) = explicitSeedWeight q c := by
  cases c <;> simp [explicitSeedRationalWeight, explicitSeedWeight]

theorem explicitSeedPalette_mass_data (q : ℕ) (f : Fin 3)
    (x : OtherPositions f → ZMod 3) :
    mass (explicitSeedWeight q)
      ((explicitSeedPalette q).completionSet f (Sum.inl ∘ x)) = explicitSeedDegree q := by
  rw [explicitSeedPalette_completion_data]
  simp only [mass, sum_disjSum, explicitSeedWeight, Sum.elim_inl,
    Sum.elim_inr, sum_const, card_singleton, card_univ, Fintype.card_fin,
    nsmul_eq_mul, Nat.cast_one, one_mul, explicitSeedDegree]
  field_simp
  ring

theorem explicitSeedPalette_mass_same_root (q : ℕ) (f : Fin 3) (a : Fin q) :
    mass (explicitSeedWeight q)
      ((explicitSeedPalette q).completionSet f (fun _ => Sum.inr a)) =
        explicitSeedDegree q := by
  classical
  rw [explicitSeedPalette_completion_same_root]
  have hs := sum_erase_add (s := (univ : Finset (SeedRootColor q)))
    (f := explicitSeedWeight q) (mem_univ (Sum.inr a))
  have hp := (explicitSeedWeight_probability q).2
  rw [hp] at hs
  change mass (explicitSeedWeight q) (univ.erase (Sum.inr a)) +
    2 / (2 * (q : ℝ) + 3) = 1 at hs
  have hd : (0 : ℝ) < 2 * (q : ℝ) + 3 := by positivity
  have he : explicitSeedDegree q + 2 / (2 * (q : ℝ) + 3) = 1 := by
    unfold explicitSeedDegree
    field_simp
    ring
  linarith

theorem explicitSeedPalette_completionDegree (q : ℕ) :
    (explicitSeedPalette q).CompletionDegreeAtLeast (explicitSeedWeight q)
      (explicitSeedDegree q) := by
  classical
  intro f x
  by_cases hdata : ∀ i, ∃ a : ZMod 3, x i = Sum.inl a
  · choose y hy using hdata
    have he : x = Sum.inl ∘ y := funext hy
    rw [he, explicitSeedPalette_mass_data]
  · by_cases hsame : ∃ a : Fin q, ∀ i, x i = Sum.inr a
    · obtain ⟨a, ha⟩ := hsame
      have he : x = fun _ => Sum.inr a := funext ha
      rw [he, explicitSeedPalette_mass_same_root]
    · have hroot : ∃ i a, x i = Sum.inr a := by
        by_contra hn
        apply hdata
        intro i
        cases he : x i with
        | inl a => exact ⟨a, rfl⟩
        | inr a => exact False.elim (hn ⟨i, a, he⟩)
      rw [explicitSeedPalette_completion_mixed q f x hroot
        (fun a ha => hsame ⟨a, ha⟩)]
      change explicitSeedDegree q ≤ ∑ c, explicitSeedWeight q c
      rw [(explicitSeedWeight_probability q).2]
      exact explicitSeedDegree_le_one q

theorem explicitSeedPalette_completionDegree_exact (q : ℕ) :
    (explicitSeedPalette q).CompletionDegreeAtLeast (explicitSeedWeight q)
      (explicitSeedDegree q) ∧
      ∃ (f : Fin 3) (x : OtherPositions f → SeedRootColor q),
        mass (explicitSeedWeight q) ((explicitSeedPalette q).completionSet f x) =
          explicitSeedDegree q := by
  refine ⟨explicitSeedPalette_completionDegree q, 0, fun _ => Sum.inl 0, ?_⟩
  exact explicitSeedPalette_mass_data q 0 (fun _ => 0)

end SingletonTransfer.CherrySeed
