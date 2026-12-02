module

public import SingletonTransfer.Palette.CoordinateDegreeSections
public import SingletonTransfer.Palette.Collision
public import SingletonTransfer.Weighted.EmpiricalSampling
public import Mathlib.Algebra.BigOperators.Field

/-!
# Actual rainbow palettes on sampled positions

The sampled palette retains exactly the injective position tuples whose
projected color tuple is allowed. Its projection is a genuine palette
homomorphism. Fixing one sampled position leaves an explicit sum over
ordered pairs of distinct other positions.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Palette

open scoped BigOperators
open WeightedKernel

universe u
variable {k m : ℕ} {V : Type u}

attribute [local instance] Classical.propDecidable

theorem injective_insertNth_iff (s : Fin (k + 1)) (x : V) (t : Fin k → V) :
    Function.Injective (Fin.insertNth s x t) ↔ Function.Injective t ∧ ∀ i, t i ≠ x := by
  constructor
  · intro h
    constructor
    · intro i j hij
      apply s.succAbove_right_injective
      apply h
      simpa only [Fin.insertNth_apply_succAbove] using hij
    · intro i hi
      apply s.succAbove_ne i
      apply h
      simpa only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] using hi
  · rintro ⟨ht, hcross⟩ i j hij
    by_cases his : i = s
    · subst i
      by_cases hjs : j = s
      · exact hjs.symm
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjs
        exact (hcross j (by simpa only [Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove] using hij.symm)).elim
    · obtain ⟨i, rfl⟩ := Fin.exists_succAbove_eq his
      by_cases hjs : j = s
      · subst j
        exact (hcross i (by simpa only [Fin.insertNth_apply_same,
          Fin.insertNth_apply_succAbove] using hij)).elim
      · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hjs
        exact congrArg s.succAbove (ht (by
          simpa only [Fin.insertNth_apply_succAbove] using hij))

theorem injective_pair_iff (a b : V) : Function.Injective ![a, b] ↔ a ≠ b := by
  constructor
  · intro h hab
    exact (by decide : (0 : Fin 2) ≠ 1) (h (by simpa using hab))
  · intro h i j hij
    fin_cases i <;> fin_cases j <;> simp_all

theorem injective_insertNth_pair_iff (s : Fin 3) (j a b : Fin m) :
    Function.Injective (Fin.insertNth s j ![a, b]) ↔ a ≠ j ∧ b ≠ j ∧ a ≠ b := by
  rw [injective_insertNth_iff, injective_pair_iff]
  simp only [Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  tauto

def sampledRainbow (P : Palette k V) (σ : Fin m → V) : Palette k (Fin m) :=
  (P.clone σ).rainbowPart

@[simp] theorem mem_sampledRainbow (P : Palette k V) (σ : Fin m → V) (t : Fin k → Fin m) :
    t ∈ (sampledRainbow P σ).tuples ↔ σ ∘ t ∈ P.tuples ∧ Function.Injective t := by
  simp only [sampledRainbow, mem_rainbowPart, mem_clone]

def sampledRainbowHom (P : Palette k V) (σ : Fin m → V) : Hom (sampledRainbow P σ) P where
  toFun := σ
  map_tuple := fun t ht => (mem_sampledRainbow P σ t).mp ht |>.1

theorem sampledRainbow_rainbow (P : Palette k V) (σ : Fin m → V) :
    (sampledRainbow P σ).Rainbow := rainbowPart_rainbow _

def otherPositionPairs (j : Fin m) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p => p.1 ≠ j ∧ p.2 ≠ j ∧ p.1 ≠ p.2)

@[simp] theorem mem_otherPositionPairs (j a b : Fin m) :
    (a, b) ∈ otherPositionPairs j ↔ a ≠ j ∧ b ≠ j ∧ a ≠ b := by
  simp only [otherPositionPairs, Finset.mem_filter, Finset.mem_univ, true_and]

theorem card_otherPositionPairs (j : Fin m) :
    (otherPositionPairs j).card = (m - 1) * (m - 2) := by
  have hinner (a : Fin m) :
      (∑ b : Fin m, if a ≠ j ∧ b ≠ j ∧ a ≠ b then 1 else 0) =
        if a ≠ j then m - 2 else 0 := by
    by_cases ha : a ≠ j
    · simp only [ne_eq, ha, not_false_eq_true, true_and, ↓reduceIte]
      have he : (Finset.univ.filter (fun b : Fin m => b ≠ j ∧ a ≠ b)) =
          (Finset.univ.erase j).erase a := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true]
        exact ⟨fun h => ⟨Ne.symm h.2, h.1⟩, fun h => ⟨h.2, Ne.symm h.1⟩⟩
      rw [← Finset.card_filter, he, Finset.card_erase_of_mem (by simp [ha])]
      simp only [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
      omega
    · simp only [ha, false_and, ↓reduceIte, Finset.sum_const_zero]
  simp only [otherPositionPairs, Finset.card_filter, Fintype.sum_prod_type, hinner]
  rw [← Finset.sum_filter]
  have he : (Finset.univ.filter (fun a : Fin m => a ≠ j)) = Finset.univ.erase j := by
    ext a
    simp
  rw [he]
  simp

/-- The fixed-color section sum before the sampled position is released. -/
def sampledSectionValue (P : Palette 3 V) (s : Fin 3) (j : Fin m) (c : V)
    (σ : Fin m → V) : ℝ :=
  (∑ p ∈ otherPositionPairs j,
    if Fin.insertNth s c ![σ p.1, σ p.2] ∈ P.tuples then (1 : ℝ) else 0) / (m : ℝ) ^ 2

theorem sampledSectionValue_nonneg (P : Palette 3 V) (s : Fin 3) (j : Fin m)
    (c : V) (σ : Fin m → V) : 0 ≤ sampledSectionValue P s j c σ := by
  unfold sampledSectionValue
  exact div_nonneg (Finset.sum_nonneg (fun p _ => by split_ifs <;> norm_num)) (sq_nonneg _)

theorem sampledRainbow_conditionalDegree (P : Palette 3 V) (σ : Fin m → V)
    (s : Fin 3) (j : Fin m) :
    conditionalDegree (sampledRainbow P σ) (uniformFinWeight m) s j =
      sampledSectionValue P s j (σ j) σ := by
  classical
  have hcomp (a b : Fin m) :
      σ ∘ Fin.insertNth s j ![a, b] = Fin.insertNth s (σ j) ![σ a, σ b] := by
    symm
    apply Fin.insertNth_eq_iff.mpr
    constructor
    · simp
    · funext i
      fin_cases i <;> simp [Fin.removeNth]
  rw [conditionalDegree_three_eq]
  simp only [mem_sampledRainbow, hcomp, injective_insertNth_pair_iff, uniformFinWeight]
  unfold sampledSectionValue
  rw [Finset.sum_div]
  simp only [otherPositionPairs, Finset.sum_filter, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro a _
  apply Finset.sum_congr rfl
  intro b _
  split_ifs <;> simp_all only [div_eq_mul_inv, pow_two, zero_mul, one_mul, mul_inv_rev]
  all_goals tauto

theorem sampledSectionValue_update_fixed (P : Palette 3 V) (s : Fin 3) (j : Fin m)
    (c : V) (σ : Fin m → V) :
    sampledSectionValue P s j c (Function.update σ j c) = sampledSectionValue P s j c σ := by
  unfold sampledSectionValue
  congr 1
  apply Finset.sum_congr rfl
  intro p hp
  have h := (mem_otherPositionPairs j p.1 p.2).mp hp
  simp only [Function.update_of_ne h.1, Function.update_of_ne h.2.1]

theorem sampledSectionValue_eq_fixed_degree (P : Palette 3 V) (s : Fin 3) (j : Fin m)
    (c : V) (σ : Fin m → V) :
    sampledSectionValue P s j c σ =
      conditionalDegree (sampledRainbow P (Function.update σ j c)) (uniformFinWeight m) s j := by
  rw [sampledRainbow_conditionalDegree, Function.update_self, sampledSectionValue_update_fixed]

end SingletonTransfer.Palette
