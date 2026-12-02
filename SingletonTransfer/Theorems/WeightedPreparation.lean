module

public import SingletonTransfer.Palette.OptimalSupport
public import SingletonTransfer.Palette.ConditionalDegreeBounds
public import SingletonTransfer.Palette.RainbowCloning

/-!
# Preparing palettes for the weighted product argument

Rainbow cloning preserves any strict density margin once enough copies are
taken. Passing to a minimum optimal support then gives an actual induced
palette with positive weights, pair coverage, and the stationarity identities.
-/

@[expose] public section

namespace SingletonTransfer.Palette

universe u
variable {k : ℕ} {V : Type u} [Fintype V]

/-- Rainbow cloning can preserve any prescribed strict Lagrangian lower bound. -/
theorem exists_rainbowBlowup_lagrangian_gt (P : Palette k V) {a : ℝ}
    (ha : a < lagrangian P) :
    ∃ L : ℕ, 0 < L ∧ a < lagrangian (P.rainbowBlowup L) := by
  have hgap : 0 < lagrangian P - a := sub_pos.mpr ha
  obtain ⟨L, hL⟩ := exists_nat_gt ((k.choose 2 : ℝ) / (lagrangian P - a) + 1)
  have hLp : (0 : ℝ) < L := lt_of_le_of_lt (by positivity) hL
  have hLn : 0 < L := Nat.cast_pos.mp hLp
  have herr : (k.choose 2 : ℝ) / L < lagrangian P - a := by
    apply (div_lt_iff₀ hLp).mpr
    have hquot : (k.choose 2 : ℝ) / (lagrangian P - a) < L := by linarith
    have hmul := (div_lt_iff₀ hgap).mp hquot
    nlinarith
  exact ⟨L, hLn, (by linarith : a < lagrangian P - (k.choose 2 : ℝ) / L).trans_le
    (lagrangian_rainbowBlowup_ge P hLn)⟩

/-- A rainbow palette has an actual pair-covered induced support with positive
optimal weights and the total-degree stationarity identity at every color. -/
theorem exists_pairCovered_stationary_induced [Nonempty V]
    (P : Palette k V) (hP : P.Rainbow) :
    ∃ s : Finset V, s.Nonempty ∧
      ∃ w : s → ℝ, IsProbabilityWeight w ∧ (∀ x, 0 < w x) ∧
        (P.induce s).Rainbow ∧ PairCoveredOn (P.induce s) Finset.univ ∧
        lagrangian (P.induce s) = lagrangian P ∧
        weightedValue (P.induce s) w = lagrangian (P.induce s) ∧
        ∀ x, totalDegree (P.induce s) w x = (k : ℝ) * lagrangian (P.induce s) := by
  obtain ⟨s, hs, w, hw, hpos, hlag, hopt, hcover⟩ := exists_pairCovered_induced_optimum P hP
  exact ⟨s, hs, w, hw, hpos, hP.induce s, hcover, hlag, hopt,
    fun x => totalDegree_eq_mul_lagrangian _ hw hopt (hpos x)⟩

/-- A palette above a nonnegative threshold receives a finite rainbow,
pair-covered palette with positive optimal weights still above that threshold.
The maps, copied color set, and induced subset are all explicit. -/
theorem exists_pairCovered_rainbow_approx (P : Palette k V) {a : ℝ}
    (ha0 : 0 ≤ a) (ha : a < lagrangian P) :
    ∃ L : ℕ, 0 < L ∧ ∃ s : Finset (V × Fin L), s.Nonempty ∧
      let Q := (P.rainbowBlowup L).induce s
      ∃ w : s → ℝ, IsProbabilityWeight w ∧ (∀ x, 0 < w x) ∧
        Q.Rainbow ∧ PairCoveredOn Q Finset.univ ∧
        weightedValue Q w = lagrangian Q ∧
        a < lagrangian Q ∧ lagrangian Q ≤ lagrangian P ∧
        Nonempty (Hom Q P) ∧
        ∀ x, totalDegree Q w x = (k : ℝ) * lagrangian Q := by
  classical
  cases isEmpty_or_nonempty V with
  | inl hv =>
    let : IsEmpty V := hv
    rw [lagrangian_of_isEmpty] at ha
    exact (not_lt_of_ge ha0 ha).elim
  | inr hv =>
    let : Nonempty V := hv
    obtain ⟨L, hL, hgt⟩ := exists_rainbowBlowup_lagrangian_gt P ha
    let : Nonempty (V × Fin L) := ⟨(Classical.choice hv, ⟨0, hL⟩)⟩
    obtain ⟨s, hs, w, hw, hpos, hR, hcover, hlag, hopt, hstat⟩ :=
      exists_pairCovered_stationary_induced (P.rainbowBlowup L) (rainbow_rainbowBlowup P L)
    let f : Hom ((P.rainbowBlowup L).induce s) P :=
      (rainbowBlowupHom P L).comp (induceHom (P.rainbowBlowup L) s)
    refine ⟨L, hL, s, hs, w, hw, hpos, hR, hcover, hopt, ?_, f.lagrangian_le, ⟨f⟩, hstat⟩
    rw [hlag]
    exact hgt

end SingletonTransfer.Palette
