module

public import SingletonTransfer.Palette.CoordinateDegreeSections
public import SingletonTransfer.Constructions.RootPalette

/-!
# Actual coordinate sections of the root construction

The identities keep the prescribed coordinate in its original position.
Data colors may repeat; only repeated roots are excluded. They therefore
apply to arbitrary palettes, without any rainbow or symmetry hypothesis.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators

universe u v

variable {k q : ℕ} {V : Type u} {W : Type v}

attribute [local instance] Classical.propDecidable

theorem comp_insertNth (f : V → W) (s : Fin (k + 1)) (x : V) (t : Fin k → V) :
    f ∘ Fin.insertNth s x t = Fin.insertNth s (f x) (f ∘ t) := by
  symm
  apply Fin.insertNth_eq_iff.mpr
  constructor
  · simp only [Function.comp_apply, Fin.insertNth_apply_same]
  · funext i
    simp only [Fin.removeNth, Function.comp_apply, Fin.insertNth_apply_succAbove]

theorem distinctRoots_insertNth_iff (s : Fin (k + 1)) (x : V ⊕ Fin q)
    (t : Fin k → V ⊕ Fin q) :
    DistinctRoots (Fin.insertNth s x t) ↔ DistinctRoots t ∧
      ∀ i r, x = Sum.inr r → t i ≠ Sum.inr r := by
  constructor
  · intro h
    constructor
    · intro i j r hi hj
      apply s.succAbove_right_injective
      apply h (s.succAbove i) (s.succAbove j) r
      · simpa only [Fin.insertNth_apply_succAbove] using hi
      · simpa only [Fin.insertNth_apply_succAbove] using hj
    · intro i r hx hi
      have he := h s (s.succAbove i) r
        (by simpa only [Fin.insertNth_apply_same] using hx)
        (by simpa only [Fin.insertNth_apply_succAbove] using hi)
      exact s.succAbove_ne i he.symm
  · rintro ⟨ht, hcross⟩ i j r hi hj
    by_cases his : i = s
    · subst i
      by_cases hjs : j = s
      · exact hjs.symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjs
        exact (hcross j r (by simpa only [Fin.insertNth_apply_same] using hi)
          (by simpa only [Fin.insertNth_apply_succAbove] using hj)).elim
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq his
      by_cases hjs : j = s
      · subst j
        exact (hcross i r (by simpa only [Fin.insertNth_apply_same] using hj)
          (by simpa only [Fin.insertNth_apply_succAbove] using hi)).elim
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjs
        exact congrArg s.succAbove (ht i j r
          (by simpa only [Fin.insertNth_apply_succAbove] using hi)
          (by simpa only [Fin.insertNth_apply_succAbove] using hj))

theorem distinctRoots_pair_iff (x y : V ⊕ Fin q) :
    DistinctRoots ![x, y] ↔ ∀ r, x = Sum.inr r → y ≠ Sum.inr r := by
  constructor
  · intro h r hx hy
    have he := h (0 : Fin 2) (1 : Fin 2) r
      (by simpa only [Matrix.cons_val_zero] using hx)
      (by simpa only [Matrix.cons_val_one, Matrix.cons_val_fin_one] using hy)
    exact (by decide : (0 : Fin 2) ≠ 1) he
  · intro h i j r hi hj
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h r (by simpa using hi) (by simpa using hj)).elim
    · exact (h r (by simpa using hj) (by simpa using hi)).elim
    · rfl

variable [Fintype V]

theorem mem_rootExtension_iff_of_hasRoot (P : Palette k V)
    {t : Fin k → V ⊕ Fin q} (ht : HasRoot t) :
    t ∈ (P.rootExtension q).tuples ↔ DistinctRoots t :=
  ⟨rootExtension_distinctRoots P, fun h => mem_rootExtension.mpr (Or.inr ⟨ht, h⟩)⟩

theorem mem_rootExtension_insertNth_root_iff (P : Palette (k + 1) V)
    (s : Fin (k + 1)) (r : Fin q) (t : Fin k → V ⊕ Fin q) :
    Fin.insertNth s (Sum.inr r) t ∈ (P.rootExtension q).tuples ↔
      DistinctRoots t ∧ ∀ i, t i ≠ Sum.inr r := by
  rw [mem_rootExtension_iff_of_hasRoot P
    (show HasRoot (Fin.insertNth s (Sum.inr r) t) from
      ⟨s, r, by simp only [Fin.insertNth_apply_same]⟩), distinctRoots_insertNth_iff]
  constructor
  · rintro ⟨ht, hcross⟩
    exact ⟨ht, fun i => hcross i r rfl⟩
  · rintro ⟨ht, hcross⟩
    refine ⟨ht, ?_⟩
    intro i b he
    have hbr : r = b := Sum.inr.inj he
    simpa only [← hbr] using hcross i

theorem mem_rootExtension_insertNth_data_iff (P : Palette (k + 1) V)
    (s : Fin (k + 1)) (x : V) (t : Fin k → V ⊕ Fin q) (ht : HasRoot t) :
    Fin.insertNth s (Sum.inl x) t ∈ (P.rootExtension q).tuples ↔ DistinctRoots t := by
  obtain ⟨i, r, hi⟩ := ht
  rw [mem_rootExtension_iff_of_hasRoot P
    (show HasRoot (Fin.insertNth s (Sum.inl x) t) from
      ⟨s.succAbove i, r, by simpa only [Fin.insertNth_apply_succAbove] using hi⟩),
    distinctRoots_insertNth_iff]
  simp

theorem mem_rootExtension_insertNth_data_data (P : Palette 3 V)
    (s : Fin 3) (x y z : V) :
    Fin.insertNth s (Sum.inl x) ![Sum.inl y, Sum.inl z] ∈ (P.rootExtension q).tuples ↔
      Fin.insertNth s x ![y, z] ∈ P.tuples := by
  have hpair : (Sum.inl : V → V ⊕ Fin q) ∘ ![y, z] = ![Sum.inl y, Sum.inl z] := by
    funext i
    fin_cases i <;> rfl
  rw [← hpair, ← comp_insertNth, inl_mem_rootExtension_iff]

theorem mem_rootExtension_insertNth_data_root (P : Palette 3 V)
    (s : Fin 3) (x y : V) (r : Fin q) :
    Fin.insertNth s (Sum.inl x) ![Sum.inl y, Sum.inr r] ∈ (P.rootExtension q).tuples := by
  apply (mem_rootExtension_insertNth_data_iff P s x _
    ⟨1, r, by simp⟩).mpr
  rw [distinctRoots_pair_iff]
  simp

theorem mem_rootExtension_insertNth_root_data (P : Palette 3 V)
    (s : Fin 3) (x y : V) (r : Fin q) :
    Fin.insertNth s (Sum.inl x) ![Sum.inr r, Sum.inl y] ∈ (P.rootExtension q).tuples := by
  apply (mem_rootExtension_insertNth_data_iff P s x _
    ⟨0, r, by simp⟩).mpr
  rw [distinctRoots_pair_iff]
  simp

theorem mem_rootExtension_insertNth_data_roots (P : Palette 3 V)
    (s : Fin 3) (x : V) (r b : Fin q) :
    Fin.insertNth s (Sum.inl x) ![Sum.inr r, Sum.inr b] ∈ (P.rootExtension q).tuples ↔ r ≠ b := by
  rw [mem_rootExtension_insertNth_data_iff P s x _ ⟨0, r, by simp⟩,
    distinctRoots_pair_iff]
  simp [ne_comm]

end SingletonTransfer.Palette
