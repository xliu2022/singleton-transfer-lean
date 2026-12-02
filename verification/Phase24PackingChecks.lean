module

public import SingletonTransfer.Regularity.ColourPackingBounds
public import SingletonTransfer.Regularity.PackedCellSplit

@[expose] public section

noncomputable section

open scoped BigOperators
open SingletonTransfer.Regularity

/-- Empty old colours and an empty total source still admit exact transport. -/
example : ∃ (w : Fin 2 → Fin 3 → ℕ) (decode : Fin 3 → Fin 2),
    (∀ i, ∑ j, w i j = 0) ∧ (∀ j, ∑ i, w i j = 0) ∧
    (∑ i, ∑ j, if decode j ≠ i then w i j else 0) = 0 := by
  obtain ⟨w, decode, hr, hc, he⟩ := exists_colour_packing (c := 2) (M := 3)
    (by decide) (fun _ => 0) (fun _ => 0) (by simp) (H := 0) (by simp)
  exact ⟨w, decode, hr, hc, Nat.eq_zero_of_le_zero (by simpa using he)⟩

/-- The actual split handles an empty source with no concentration premise. -/
example (f : Fin 0 → Fin 2) :
    ∃ (decode : Fin 3 → Fin 2) (g : Fin 0 → Fin 3),
      (∀ j, (labelCell g j).card = 0) ∧
      (changedLabels f (decode ∘ g)).card = 0 := by
  obtain ⟨w, decode, g, _, _, _, hs, he, _⟩ :=
    exists_packed_split_test_counts (M := 3) (by decide) f (fun _ => 0)
      (by simp) (H := 0) (by simp) (fun _ : Fin 1 => (∅ : Finset (Fin 0)))
      (η := 0) (by norm_num) (by
        intro i hi
        obtain ⟨x, _⟩ := hi
        exact Fin.elim0 x)
  exact ⟨decode, g, hs, Nat.eq_zero_of_le_zero (by simpa using he)⟩

/-- The decoding budget is selected before all actual source and ambient data. -/
example (b M₀ D : ℕ) (hD : 0 < D) (ρ : ℝ) (hρ : 0 < ρ) :
    ∃ M : ℕ, 0 < M ∧ M₀ ≤ M ∧ D ∣ M ∧ (2 * b : ℝ) ≤ ρ * M ∧
      ∀ c n N : ℕ, c ≤ b → n ≤ N → M ≤ N →
        ((c * (n / M + 1) : ℕ) : ℝ) ≤ ρ * N := by
  exact exists_colourPacking_parameters_divisible b M₀ D hD hρ
