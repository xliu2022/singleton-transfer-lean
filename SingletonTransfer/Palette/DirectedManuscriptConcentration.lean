module

public import SingletonTransfer.Palette.DirectedManuscriptParameters
public import SingletonTransfer.Weighted.ManuscriptRootPartitionConcentration
public import SingletonTransfer.Weighted.CoordinateClosureMass

/-! # Directed concentration for every order satisfying the manuscript inequalities -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.Palette

open WeightedKernel Reduced.Sampling InjectionChannel

universe u
variable {X : Type u} [Fintype X] [DecidableEq X] {t h q : ℕ} {r : ℝ}

theorem Independent.exists_directed_manuscript_closure
    {P : Fin t → Palette 3 X} {U : Finset (Fin t → X)}
    (hU : (pi P).Independent U) (hh : 3 ≤ h) (hr : 0 < r)
    (hrr : r < directedManuscriptRadius h)
    (H : DirectedManuscriptOrderConditions h (Fintype.card X) r)
    (hR : ∀ i, (P i).Rainbow)
    (hP : ∀ i, (P i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hmass : directedManuscriptEta h * r ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) U) :
    ∃ (i : Fin t) (D : Finset X), mass (uniformWeight X) D ≤ r ∧
      ∀ a, a ∉ D → coordinateMean (fun _ : Fin t => uniformWeight X)
        (indicator U) i a ≤ directedManuscriptXi h (Fintype.card X) := by
  have hh1 : 1 ≤ h := by omega
  let η := directedManuscriptEta h
  let τ := directedManuscriptTau h
  let ε := directedManuscriptEpsilon (Fintype.card X)
  have hη : 0 < η := directedManuscriptEta_pos hh1
  have hτ : 0 < τ := directedManuscriptTau_pos hh1
  obtain ⟨hrη, hrτ, hr16, _⟩ := directedManuscriptRadius_bounds hrr
  have hlarge : 1024 * (3 * r) ^ 2 ≤ η * r / 2 := by
    have hm := mul_le_mul_of_nonneg_right hrη.le hr.le
    change r * r ≤ (η / 20000) * r at hm
    nlinarith only [hm]
  have hthreshold : τ ≤ (1 / 64 : ℝ) * ((η * r / 2) / (3 * r)) ^ (3 / 2 : ℝ) := by
    have he : (η * r / 2) / (3 * r) = η / 6 := by field_simp; ring
    rw [he]
    have hp := directedManuscript_heavy_threshold hh1
    linarith only [hp, hτ]
  have herr : error (Fin 1) X ≤ ε := by
    simp only [error, denominator, Fintype.card_fin, Nat.cast_one, ε,
      directedManuscriptEpsilon, le_refl]
  obtain ⟨hpinerror, hpinbudget⟩ := H.pin_budgets hh1 hr hrr
  obtain ⟨i, a, b, hab, _, _, hD, hout⟩ := hU.exists_directed_closure_cylinder hR hr
    (by linarith only [hr16]) (H.epsilon_pos hr hrr).le hτ
    (by linarith only [hrτ, hτ]) hP (H.order_large hr hrr) herr hlarge
    (by convert H.heavy_error using 1; ring) hthreshold
    ((H.closure_delete hh1 hr hrr).trans hmass) hpinerror hpinbudget (le_refl _)
  exact ⟨i, ((P i).directedNeighbors a b)ᶜ, hD, hout⟩

theorem directed_manuscript_root_concentration [Nonempty (Fin t)]
    (hh : 3 ≤ h) (hr : 0 < r) (hrr : r < directedManuscriptRadius h)
    (hqr : (q : ℝ) * r < 1)
    (H : DirectedManuscriptOrderConditions h (Fintype.card X) r)
    (P : Fin t → Palette 3 X) (χ : (Fin t → X) → Option (Fin q))
    (hR : ∀ i, (P i).Rainbow)
    (hP : ∀ i, (P i).HasMinCodegree ((1 - r) * Fintype.card X))
    (hχ : ∀ l, (pi P).Independent (RootPartition.fiber χ l))
    (hdata : mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.data χ) ≤
      directedManuscriptEta h) :
    ∃ (j : Fin t) (L : Finset (Fin q)),
      ((Lᶜ).card : ℝ) * r < 107 * directedManuscriptEta h ∧
      (∀ l ∈ L, 9 * r / 10 < mass (uniformWeight X)
        (RootPartition.largeSection χ (uniformWeight X) j l)) ∧
      ∀ l l', l ≠ l' → Disjoint (RootPartition.largeSection χ (uniformWeight X) j l)
        (RootPartition.largeSection χ (uniformWeight X) j l') := by
  have hh1 : 1 ≤ h := by omega
  have hn : 0 < Fintype.card X := by have := H.order_large hr hrr; omega
  let instX : Nonempty X := Fintype.card_pos_iff.mp hn
  have hμ : IsProbabilityWeight (uniformWeight X) := isProbabilityWeight_uniformWeight
  let η := directedManuscriptEta h
  let ξ := directedManuscriptXi h (Fintype.card X)
  have hη : 0 < η := directedManuscriptEta_pos hh1
  have hη1 : η ≤ 1 := (directedManuscriptEta_le hh1).trans (by norm_num)
  have hξ : 0 ≤ ξ := by
    exact div_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
      (directedManuscriptTau_pos hh1).le
  have hc (l : Fin q) (hl : η * r ≤
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l)) :
      ∃ (i : Fin t) (D : Finset X), mass (uniformWeight X) D ≤ r ∧
        ∀ a, a ∉ D → coordinateMean (fun _ : Fin t => uniformWeight X)
          (indicator (RootPartition.fiber χ l)) i a ≤ ξ :=
    (hχ l).exists_directed_manuscript_closure hh hr hrr H hR hP hl
  have hs (l : Fin q) :
      mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l) ≤ r + ξ := by
    by_cases hl : η * r ≤ mass (piWeight (fun _ : Fin t => uniformWeight X)) (RootPartition.fiber χ l)
    · obtain ⟨i, D, hD, hout⟩ := hc l hl
      exact (mass_le_coordinate_closure (fun _ => hμ) _ i D hξ hout).trans
        (by linarith only [hD])
    · have hh' := lt_of_not_ge hl
      have hm := mul_le_mul_of_nonneg_right hη1 hr.le
      linarith only [hh', hm, hξ]
  have hηsmall : 3 * η < 1 / 4 := by
    have hh' := directedManuscriptEta_le hh1
    norm_num at hh'
    linarith only [hh']
  have hsmall : 4 * ξ < 3 * r / 50 := by
    have hh' := H.closure_square
    have hr16 := (directedManuscriptRadius_bounds hrr).2.2.1
    have hm := mul_le_mul_of_nonneg_right hr16.le hr.le
    change ξ ≤ r ^ 2 / 100 at hh'
    nlinarith only [hh', hm, hr]
  exact RootPartition.exists_manuscript_concentrated_root_coordinate χ hμ hr hξ hη
    (by simpa only [Fintype.card_fin] using hqr)
    (by simpa only [Fintype.card_fin] using H.q_xi_le hh1 hqr)
    hηsmall hs hc hdata hsmall

end SingletonTransfer.Palette
