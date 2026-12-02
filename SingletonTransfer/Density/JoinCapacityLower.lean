module

public import SingletonTransfer.Density.CoordinateJoinCollision
public import SingletonTransfer.Density.JoinCapacity
public import SingletonTransfer.Transforms.PsiJoinRounding

/-! # The asymptotic lower bound from the actual rounded finite join -/

@[expose] public section

noncomputable section

namespace SingletonTransfer.JoinDensity

open KGraph TestSystem

attribute [local instance] Classical.propDecidable

universe u v

variable {k : ℕ} {ι : Type u} {C : ι → Type v}

/-- Every strict lower rational density is attained by actual finite joins.
The old host is taken at half the desired error; birthday and rounding losses
are paid by its sufficiently large order. -/
theorem realizable_below_psi {F : ∀ i, KGraph k (C i)} (q : ℕ) (S : TestSystem k)
    (hk : 2 ≤ k) (f : Fin k) (hf : Avoids S f) {a b : ℝ}
    (ha : TestDensity.admissible F S a) (hb : b < psi q a) :
    realizable F q S b := by
  intro η hη N
  have hgap : 0 < psi q a - b := sub_pos.mpr hb
  obtain ⟨K, hK⟩ := exists_nat_ge (1 / (psi q a - b))
  obtain ⟨L, hL⟩ := exists_nat_ge ((k.choose 2 : ℝ) / (η / 2))
  obtain ⟨n, hn, G, hfree, hG⟩ := ha.2.2 (η / 2) (half_pos hη)
    (max N (max 1 (max K L)))
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hrest : max 1 (max K L) ≤ n := (le_max_right _ _).trans hn
  have hnpos : 0 < n := lt_of_lt_of_le Nat.zero_lt_one ((le_max_left _ _).trans hrest)
  have hKn : K ≤ n := (le_max_left K L).trans ((le_max_right _ _).trans hrest)
  have hLn : L ≤ n := (le_max_right K L).trans ((le_max_right _ _).trans hrest)
  let t := ⌊(1 - a) * (n : ℝ)⌋₊
  let H := CoordinateJoin.graph G q t
  let m := Fintype.card (CoordinateJoin.Vertex (Fin n) q t)
  have hnm : n ≤ m := by
    dsimp [m]
    rw [CoordinateJoin.vertex_card, Fintype.card_fin]
    exact Nat.le_add_right _ _
  have hmpos : 0 < m := hnpos.trans_le hnm
  have hmreal : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
  have hKg : 1 / (psi q a - b) ≤ (m : ℝ) := hK.trans (Nat.cast_le.mpr (hKn.trans hnm))
  have hgapm : 1 ≤ (psi q a - b) * m := by
    have h := (div_le_iff₀ hgap).mp hKg
    nlinarith
  have hLg : (k.choose 2 : ℝ) / (η / 2) ≤ (m : ℝ) :=
    hL.trans (Nat.cast_le.mpr (hLn.trans hnm))
  have hcollision : (k.choose 2 : ℝ) / m ≤ η / 2 := by
    apply (div_le_iff₀ hmreal).mpr
    have h := (div_le_iff₀ (half_pos hη)).mp hLg
    nlinarith
  have hround : (1 - a) * n - 1 ≤ (1 - psi q a) * m ∧
      (t : ℝ) ≤ (1 - psi q a) * m := by
    simpa only [m, CoordinateJoin.vertex_card, Fintype.card_fin, Nat.cast_add,
      Nat.cast_mul, t] using psi_join_floor_deficit_bounds q n ha.2.1
  have hdata : (1 - a) * Fintype.card (Fin n) ≤
      (1 - b) * Fintype.card (CoordinateJoin.Vertex (Fin n) q t) := by
    rw [Fintype.card_fin]
    change (1 - a) * (n : ℝ) ≤ (1 - b) * m
    nlinarith [hround.1]
  have hroot : (t : ℝ) ≤
      (1 - b) * Fintype.card (CoordinateJoin.Vertex (Fin n) q t) := by
    change (t : ℝ) ≤ (1 - b) * m
    nlinarith [hround.2]
  have hpositions : 0 < Fintype.card (OtherPositions f) := by
    rw [card_otherPositions]
    omega
  obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp hpositions
  have hH : H.TestDense S b η := by
    have hH' := CoordinateJoin.testDense_of_deficit_bounds G hG (half_pos hη).le
      f hf i₀ hdata hroot (CoordinateJoin.collision_card_le
        (V := CoordinateJoin.Vertex (Fin n) q t) hmpos)
    exact hH'.mono_error (by change η / 2 + (k.choose 2 : ℝ) / m ≤ η; linarith)
  let P := CoordinateJoin.partition F G q t (by omega) hfree
  let e := Fintype.equivFin (CoordinateJoin.Vertex (Fin n) q t)
  refine ⟨m, hNn.trans hnm, H.relabel e, ?_, hH.relabel e⟩
  exact ⟨P.comap (H.relabelInverseEmbedding e)⟩

theorem psi_admissible_le_capacity {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (S : TestSystem k)
    (hk : 2 ≤ k) (f : Fin k) (hf : Avoids S f) {a : ℝ}
    (ha : TestDensity.admissible F S a) : psi q a ≤ capacity F q S := by
  by_contra hn
  obtain ⟨b, hcb, hbp⟩ := exists_between (lt_of_not_ge hn)
  have hb0 : 0 ≤ b := (capacity_nonneg hF q S).trans hcb.le
  have hb1 : b ≤ 1 := hbp.le.trans (psi_le_one q ha.2.1)
  have hbc := le_capacity ⟨hb0, hb1, realizable_below_psi q S hk f hf ha hbp⟩
  exact (not_le_of_gt hcb) hbc

/-- The lower half of the rational join-capacity identity, including zero
input density and arbitrary finite forbidden families. -/
theorem psi_le_capacity {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (S : TestSystem k)
    (hk : 2 ≤ k) (hS : (S.biUnion id).card = k - 1) :
    psi q (TestDensity.density F S) ≤ capacity F q S := by
  obtain ⟨f, hf, _⟩ := exists_freeCoordinate_of_card_union S (by omega) hS
  have ha1 := TestDensity.density_le_one hF S
  by_contra hn
  have hlt : capacity F q S < psi q (TestDensity.density F S) := lt_of_not_ge hn
  obtain ⟨a, ha, hacut⟩ := TestDensity.exists_admissible_gt hF
    (show TestDensity.density F S -
      (psi q (TestDensity.density F S) - capacity F q S) < TestDensity.density F S by linarith)
  have haa := TestDensity.le_density ha
  have hdena := psi_denominator_ge_one q ha.2.1
  have hdenb := psi_denominator_ge_one q ha1
  have hprod : 1 ≤ (1 + (q : ℝ) * (1 - a)) *
      (1 + (q : ℝ) * (1 - TestDensity.density F S)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hdena) (sub_nonneg.mpr hdenb)]
  have hdiff : psi q (TestDensity.density F S) - psi q a ≤
      TestDensity.density F S - a := by
    rw [psi_sub_psi q ha.2.1 ha1]
    exact div_le_self (sub_nonneg.mpr haa) hprod
  have halower := psi_admissible_le_capacity hF q S hk f hf ha
  linarith

/-- The complete one-free-coordinate join-capacity identity, proved from
actual finite hosts on both sides. -/
theorem capacity_eq_psi {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (S : TestSystem k)
    (hk : 2 ≤ k) (hS : (S.biUnion id).card = k - 1) :
    capacity F q S = psi q (TestDensity.density F S) :=
  le_antisymm (capacity_le_psi hF S q (by omega) hS) (psi_le_capacity hF q S hk hS)

/-- The hereditary-class lower bound for any actual graph outside the join
class.  The same output graph can be used for every one-free-coordinate test
system, since its obstruction hypothesis is independent of those tests. -/
theorem psi_le_density_of_outside {F : ∀ i, KGraph k (C i)}
    (hF : ∀ i, (F i).edges.Nonempty) (q : ℕ) (S : TestSystem k)
    (hk : 2 ≤ k) (hS : (S.biUnion id).card = k - 1)
    {V : Type*} [DecidableEq V] (H : KGraph k V)
    (hout : ¬ Nonempty (JoinPartition F H (Fin q))) :
    psi q (TestDensity.density F S) ≤ TestDensity.density (fun _ : Unit => H) S := by
  rw [← capacity_eq_psi hF q S hk hS]
  exact capacity_le_density_of_outside hF q S H hout

end SingletonTransfer.JoinDensity
