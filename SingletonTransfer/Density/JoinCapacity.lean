module

public import SingletonTransfer.Density.JoinCapacityUpper

/-! # Capacity of the actual finite-family join class -/

@[expose] public section

namespace SingletonTransfer.JoinDensity

open KGraph TestSystem

universe u v w

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

def realizable (F : ∀ i, KGraph k (C i)) (q : ℕ) (S : TestSystem k) (d : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : KGraph k (Fin n),
    Nonempty (JoinPartition F G (Fin q)) ∧ G.TestDense S d η

def admissible (F : ∀ i, KGraph k (C i)) (q : ℕ) (S : TestSystem k) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F q S d

noncomputable def capacity (F : ∀ i, KGraph k (C i)) (q : ℕ) (S : TestSystem k) : ℝ :=
  sSup {d | admissible F q S d}

theorem admissible_zero {F : ∀ i, KGraph k (C i)} (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (S : TestSystem k) : admissible F q S 0 := by
  refine ⟨le_rfl, zero_le_one, ?_⟩
  intro η hη N
  let P : JoinPartition F (empty k (Fin N)) (Fin q) := {
    color := fun _ => none
    independent := by intro a e he; exact False.elim (Finset.notMem_empty e he)
    data_free := by
      intro i f
      exact False.elim (empty_freeFamily F hF i ⟨f⟩)
  }
  exact ⟨N, le_rfl, empty k (Fin N), ⟨P⟩, (empty k (Fin N)).testDense_zero S hη.le⟩

theorem admissible_bddAbove (F : ∀ i, KGraph k (C i)) (q : ℕ) (S : TestSystem k) :
    BddAbove {d | admissible F q S d} := ⟨1, fun _ hd => hd.2.1⟩

theorem le_capacity {F : ∀ i, KGraph k (C i)} {q : ℕ} {S : TestSystem k} {d : ℝ}
    (hd : admissible F q S d) : d ≤ capacity F q S :=
  le_csSup (admissible_bddAbove F q S) hd

theorem capacity_nonneg {F : ∀ i, KGraph k (C i)} (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (S : TestSystem k) : 0 ≤ capacity F q S :=
  le_capacity (admissible_zero hF q S)

theorem capacity_le {F : ∀ i, KGraph k (C i)} (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (S : TestSystem k) {b : ℝ}
    (h : ∀ d, admissible F q S d → d ≤ b) : capacity F q S ≤ b :=
  csSup_le ⟨0, admissible_zero hF q S⟩ h

theorem capacity_le_one {F : ∀ i, KGraph k (C i)} (hF : ∀ i, (F i).edges.Nonempty)
    (q : ℕ) (S : TestSystem k) : capacity F q S ≤ 1 :=
  capacity_le hF q S (fun _ hd => hd.2.1)

/-- The quantitative forcing result at the transformed input density itself. -/
theorem eventually_no_joinPartition {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) (q : ℕ)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f)
    {d : ℝ} (hd : d ≤ 1) (hgap : psi q (TestDensity.density F S) < d) :
    ∃ η : ℝ, 0 < η ∧ ∃ N : ℕ, 0 < N ∧
      ∀ (V : Type w) [Fintype V] [DecidableEq V], N ≤ Fintype.card V →
        ∀ G : KGraph k V, G.TestDense S d η →
          ¬ Nonempty (JoinPartition F G (Fin q)) := by
  let a := TestDensity.density F S
  have ha0 : 0 ≤ a := TestDensity.density_nonneg hF S
  have ha1 : a ≤ 1 := TestDensity.density_le_one hF S
  have ha : a < 1 := by
    by_contra hn
    have heq : a = 1 := le_antisymm ha1 (le_of_not_gt hn)
    rw [show TestDensity.density F S = 1 from heq, psi_one] at hgap
    linarith
  let ε : ℝ := min ((d - psi q a) / 2) ((1 - a) / 2)
  have hε : 0 < ε := lt_min (by dsimp [a]; linarith) (by linarith)
  have hεgap : ε ≤ (d - psi q a) / 2 := min_le_left _ _
  have hεone : ε ≤ (1 - a) / 2 := min_le_right _ _
  let b := a + ε
  have hb0 : 0 ≤ b := by dsimp [b]; linarith
  have hb1 : b < 1 := by dsimp [b]; linarith
  have hab : a < b := by dsimp [b]; linarith
  have hdena := psi_denominator_ge_one q ha1
  have hdenb := psi_denominator_ge_one q hb1.le
  have hden : 1 ≤ (1 + (q : ℝ) * (1 - a)) * (1 + (q : ℝ) * (1 - b)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdena) (sub_nonneg.mpr hdenb)]
  have hdiff : psi q b - psi q a ≤ b - a := by
    rw [psi_sub_psi q ha1 hb1.le]
    exact div_le_self (sub_nonneg.mpr hab.le) hden
  have hbd : psi q b < d := by dsimp [b] at hdiff; dsimp [a] at *; linarith
  exact eventually_no_joinPartition_of_forcing_density F S q f hf hc hb0 hb1 hab hd hbd

/-- The upper half of the manuscript's join-capacity identity. -/
theorem capacity_le_psi {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (S : TestSystem k) (q : ℕ)
    (hk : 0 < k) (hS : (S.biUnion id).card = k - 1) :
    capacity F q S ≤ psi q (TestDensity.density F S) := by
  obtain ⟨f, hf, hc⟩ := exists_freeCoordinate_of_card_union S hk hS
  apply capacity_le hF q S
  intro d hd
  by_contra hn
  obtain ⟨η, hη, N, _, hN⟩ :=
    eventually_no_joinPartition hF S q f hf hc hd.2.1 (lt_of_not_ge hn)
  obtain ⟨n, hn, G, hP, hG⟩ := hd.2.2 η hη N
  exact hN (Fin n) (by simpa using hn) G hG hP

/-- Every graph outside the hereditary join class has at least the class's
actual test-density capacity. -/
theorem capacity_le_density_of_outside {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (S : TestSystem k)
    {V : Type w} [DecidableEq V] (H : KGraph k V)
    (hout : ¬ Nonempty (JoinPartition F H (Fin q))) :
    capacity F q S ≤ TestDensity.density (fun _ : Unit => H) S := by
  apply capacity_le hF q S
  intro d hd
  apply TestDensity.le_density
  refine ⟨hd.1, hd.2.1, ?_⟩
  intro η hη N
  obtain ⟨n, hn, G, ⟨P⟩, hG⟩ := hd.2.2 η hη N
  exact ⟨n, hn, G, fun _ => P.free_of_outside hout, hG⟩

end SingletonTransfer.JoinDensity
