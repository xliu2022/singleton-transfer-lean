module

public import SingletonTransfer.Reduced.ConditionalSamplingBounds
public import SingletonTransfer.Palette.RainbowDegreeSampling
public import SingletonTransfer.Density.SamplingPair

/-!
# Round collisions after fixing one occurrence

In a ternary constituent, fixing one round leaves three possible pair
collisions. Each has probability `1/r`, so their total contribution is
at most `3/r` for every prescribed round.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Reduced.Sampling

open SamplingProbability

variable {r : ℕ}

theorem finiteProb_fixed_round_collision_le (hr : 0 < r) (i : Fin 3) (b : Fin r) :
    finiteProb (fun w : Fin 3 → Fin r => ¬ Function.Injective (Function.update w i b)) ≤
      3 / (r : ℝ) := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  let p := i.succAbove (0 : Fin 2)
  let q := i.succAbove (1 : Fin 2)
  have hpq : p ≠ q := fun h => (by decide : (0 : Fin 2) ≠ 1)
    (i.succAbove_right_injective h)
  have he (w : Fin 3 → Fin r) :
      Function.update w i b = Fin.insertNth i b ![w p, w q] := by
    rw [← Fin.insertNth_removeNth]
    congr 1
    funext j
    fin_cases j <;> rfl
  have hcover (w : Fin 3 → Fin r) :
      ¬ Function.Injective (Function.update w i b) →
        (w p = b ∨ w q = b) ∨ w p = w q := by
    rw [he, Palette.injective_insertNth_pair_iff]
    tauto
  have hsingle : finiteProb (fun x : Fin r => x = b) = 1 / (r : ℝ) := by
    have hs : (Finset.univ.filter (fun x : Fin r => x = b)) = {b} := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    unfold finiteProb
    rw [hs]
    simp only [Finset.card_singleton, Nat.cast_one, Fintype.card_fin]
  have h₁ : finiteProb (fun w : Fin 3 → Fin r => w p = b) = 1 / (r : ℝ) := by
    exact (finiteProb_sample_eval p (fun x : Fin r => x = b)).trans hsingle
  have h₂ : finiteProb (fun w : Fin 3 → Fin r => w q = b) = 1 / (r : ℝ) := by
    exact (finiteProb_sample_eval q (fun x : Fin r => x = b)).trans hsingle
  have h₃ : finiteProb (fun w : Fin 3 → Fin r => w p = w q) = 1 / (r : ℝ) := by
    simpa only [Fintype.card_fin] using finiteProb_collision (V := Fin r) hpq
  have h := (finiteProb_mono hcover).trans
    ((finiteProb_or_le (fun w : Fin 3 → Fin r => w p = b ∨ w q = b)
      (fun w => w p = w q)).trans
      (add_le_add (finiteProb_or_le (fun w : Fin 3 → Fin r => w p = b)
        (fun w => w q = b)) (le_refl _)))
  rw [h₁, h₂, h₃, show 1 / (r : ℝ) + 1 / r + 1 / r = 3 / r by ring] at h
  convert h using 1

/-- Nonnegative profile values with a lower bound away from collisions
retain that bound up to the explicit fixed-round collision fraction. -/
theorem average_fixed_round_lower (hr : 0 < r) (i : Fin 3) (b : Fin r)
    (g : (Fin 3 → Fin r) → ℝ) {d : ℝ} (hd : d ≤ 1)
    (hg : ∀ w, 0 ≤ g w)
    (hgood : ∀ w, Function.Injective (Function.update w i b) → d ≤ g w) :
    d - 3 / (r : ℝ) ≤ average g := by
  classical
  let : NeZero r := ⟨hr.ne'⟩
  have hp (w : Fin 3 → Fin r) :
      d ≤ g w + (if ¬ Function.Injective (Function.update w i b) then 1 else 0) := by
    by_cases h : Function.Injective (Function.update w i b)
    · simpa only [h, not_true_eq_false, ↓reduceIte, add_zero] using hgood w h
    · simp only [h, not_false_eq_true, ↓reduceIte]
      linarith only [hd, hg w]
  have h := average_mono hp
  rw [average_const, average_add] at h
  have hc : average (fun w : Fin 3 → Fin r =>
      if ¬ Function.Injective (Function.update w i b) then (1 : ℝ) else 0) ≤ 3 / (r : ℝ) := by
    convert finiteProb_fixed_round_collision_le hr i b using 1
    rw [finiteProb_eq_average_indicator]
  linarith only [h, hc]

end SingletonTransfer.Reduced.Sampling
