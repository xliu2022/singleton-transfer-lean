module

public import SingletonTransfer.Weighted.TothProductExpansion
public import Mathlib.Logic.Equiv.Prod

/-! # Finite dependent tensor products preserve independent-neighborhood expansion -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.GraphExpansion

universe u v w

section Transport

variable {X : Type u} {Y : Type v} [Fintype X] [Fintype Y]
  [DecidableEq X] [DecidableEq Y]

omit [DecidableEq X] in
theorem Expansion.comap {H : Y → Y → Prop} {b : ℝ}
    (hH : Expansion H b) (e : X ≃ Y) :
    Expansion (fun x y => H (e x) (e y)) b := by
  classical
  intro U hind
  have hi : Independent H (U.image e) := by
    intro x hx y hy hxy
    obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y', hy', rfl⟩ := Finset.mem_image.mp hy
    exact hind x' hx' y' hy' hxy
  have hn : neighbors H (U.image e) =
      (neighbors (fun x y => H (e x) (e y)) U).image e := by
    ext y
    constructor
    · intro hy
      obtain ⟨z, hz, hyz⟩ := (mem_neighbors H _ y).mp hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
      refine Finset.mem_image.mpr ⟨e.symm y, ?_, e.apply_symm_apply y⟩
      exact (mem_neighbors _ U _).mpr ⟨x, hx, by simpa using hyz⟩
    · intro hy
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
      obtain ⟨z, hz, hxz⟩ := (mem_neighbors _ U x).mp hx
      exact (mem_neighbors H _ _).mpr ⟨e z, Finset.mem_image.mpr ⟨z, hz, rfl⟩, hxz⟩
  have hh := hH (U.image e) hi
  rw [hn, Finset.card_image_of_injective _ e.injective,
    Finset.card_image_of_injective _ e.injective] at hh
  exact hh

end Transport

variable {ι : Type u} {X : ι → Type v} [Fintype ι] [DecidableEq ι]
  [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)]

def piRelation (G : ∀ i, X i → X i → Prop) (x y : ∀ i, X i) : Prop :=
  ∀ i, G i (x i) (y i)

omit [Fintype ι] [DecidableEq ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem piRelation_symmetric {G : ∀ i, X i → X i → Prop}
    (hG : ∀ i, Std.Symm (G i)) : Std.Symm (piRelation G) :=
  ⟨fun x y h i => (hG i).symm (x i) (y i) (h i)⟩

omit [Fintype ι] [∀ i, Fintype (X i)] [∀ i, DecidableEq (X i)] in
theorem piRelation_split (G : ∀ i, X i → X i → Prop) (i : ι) :
    (fun x y => product (G i) (piRelation (fun j : { j // j ≠ i } => G j))
      (Equiv.piSplitAt i X x) (Equiv.piSplitAt i X y)) = piRelation G := by
  funext x y
  apply propext
  change (G i (x i) (y i) ∧ ∀ j : { j // j ≠ i }, G j (x j) (y j)) ↔
    ∀ j, G j (x j) (y j)
  constructor
  · rintro ⟨hi, hrest⟩ j
    by_cases hji : j = i
    · subst j
      exact hi
    · exact hrest ⟨j, hji⟩
  · intro h
    exact ⟨h i, fun j => h j⟩

theorem expansion_pi {G : ∀ i, X i → X i → Prop} {b : ℝ}
    (hG : ∀ i, Expansion (G i) b) (hb : 1 ≤ b)
    (hs : ∀ i, Std.Symm (G i)) : Expansion (piRelation G) b := by
  classical
  generalize hn : Fintype.card ι = n
  induction n using Nat.strong_induction_on generalizing ι with
  | h n ih =>
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      let : IsEmpty ι := hempty
      intro U hind
      have hU : U = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun x hx =>
        hind x hx x hx (fun i => isEmptyElim i)
      simp [hU, neighbors]
    | inr hnonempty =>
      obtain ⟨i⟩ := hnonempty
      have hcard : Fintype.card { j : ι // j ≠ i } < n := by
        rw [← hn]
        exact Fintype.card_subtype_lt (x := i) (not_not.mpr rfl)
      have hrest := ih (Fintype.card { j : ι // j ≠ i }) hcard
        (ι := { j : ι // j ≠ i }) (X := fun j => X j)
        (G := fun j => G j) (fun j => hG j) (fun j => hs j) rfl
      have hp := ((hG i).product hrest hb (hs i)
        (piRelation_symmetric (fun j : { j // j ≠ i } => hs j))).comap
          (Equiv.piSplitAt i X)
      simpa only [piRelation_split] using hp

theorem independent_pi_mass_le {G : ∀ i, X i → X i → Prop} {b r : ℝ}
    (hG : ∀ i, Expansion (G i) b) (hb : 1 ≤ b)
    (hs : ∀ i, Std.Symm (G i)) (hr : 0 ≤ r) (hbr : r * (b + 1) = 1)
    {U : Finset (∀ i, X i)} (hind : Independent (piRelation G) U) :
    (U.card : ℝ) ≤ r * Fintype.card (∀ i, X i) :=
  (expansion_pi hG hb hs).independent_mass_le hr hbr hind

end SingletonTransfer.GraphExpansion
