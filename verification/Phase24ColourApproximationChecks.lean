module

public import SingletonTransfer.Regularity.ColourApproximationRegularity

/-!
A finite nonempty source checks the whole colour-approximation composition,
including an empty old colour, a nonzero quotient-and-remainder correction,
the numerical concentration budget, and nonempty output colours.
-/

@[expose] public section

noncomputable section

namespace SingletonTransfer.Regularity.Phase24ColourApproximationChecks

open RandomSplit

private def ambient : Finset (Fin 32768) := Finset.univ

private def oldColour : ambient → Fin 2 := fun _ => 0

example : ∃ (g : ambient → Fin 3) (decode : Fin 3 → Fin 2),
    (∀ j, (cell ambient g j).card = if j.val < 2 then 10923 else 10922) ∧
    (changedLabels oldColour (decode ∘ g)).card ≤ 21846 ∧
    (∀ j, RegularOn (cell ambient g j) ambient (fun B => B = ambient)
      (3 : ℝ)⁻¹ (1 / 2)) ∧
    (∀ j, (cell ambient g j).Nonempty) := by
  classical
  have htail : 12 * Real.exp (-16) < 1 := by
    have hlarge : 12 < Real.exp 16 := lt_of_lt_of_le (by norm_num) (Real.add_one_le_exp 16)
    rw [Real.exp_neg]
    exact (mul_inv_lt_iff₀ (Real.exp_pos 16)).mpr (by simpa only [one_mul] using hlarge)
  have hlabel (i : Fin 2) : labelCell oldColour i =
      if i = 0 then Finset.univ else ∅ := by
    ext x
    by_cases hi : i = 0
    · subst i
      simp only [mem_labelCell, oldColour, ↓reduceIte, Finset.mem_univ]
    · simp only [mem_labelCell, oldColour, hi, ↓reduceIte, Finset.notMem_empty, iff_false]
      exact Ne.symm hi
  obtain ⟨g, decode, hsize, hedit, hregular, hnonempty⟩ :=
    exists_equitable_colour_approximation_regular (M := 3) ambient
      (by simp [ambient]) (by norm_num) (by norm_num) oldColour {ambient}
      (test := fun B => B = ambient)
      (by intro B hB _; simpa only [Finset.mem_singleton] using hB)
      (θ := 1 / 64) (δ := 0) (γ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num)
      (by norm_num [ambient])
      (by intro i B hB _ _; subst B; simp)
      (by
        intro i hi
        by_cases hi0 : i = 0
        · rw [hlabel, ite_eq_left hi0, Finset.card_univ, Fintype.card_coe]
          norm_num only [Finset.card_singleton, ambient, Finset.card_univ, Fintype.card_fin]
          exact htail
        · rw [hlabel, ite_eq_right hi0] at hi
          exact (Finset.not_nonempty_empty hi).elim)
      (by norm_num)
  refine ⟨g, decode, ?_, ?_, hregular, hnonempty (by norm_num [ambient])⟩
  · intro j
    rw [hsize]
    norm_num [ambient, equitableTarget]
    split_ifs <;> norm_num
  · simpa [ambient] using hedit

end SingletonTransfer.Regularity.Phase24ColourApproximationChecks
