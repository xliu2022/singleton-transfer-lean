module

public import SingletonTransfer.Density.IteratedDirectedTree

/-! The exact directed join-class capacity, defined by arbitrarily large actual finite hosts. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedJoinDensity

open Palette

universe u v w z
variable {ι : Type u} {C : ι → Type v}

def realizable (F : ∀ i, Palette 3 (C i)) (q : ℕ) (d : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : Palette 3 (Fin n),
    G.Rainbow ∧ Nonempty (JoinPartition F G (Fin q)) ∧ G.HasMinCodegree (d*n)

def admissible (F : ∀ i, Palette 3 (C i)) (q : ℕ) (d : ℝ) : Prop :=
  0 ≤ d ∧ d ≤ 1 ∧ realizable F q d

def capacity (F : ∀ i, Palette 3 (C i)) (q : ℕ) : ℝ :=
  sSup {d | admissible F q d}

theorem admissible_zero {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) (q : ℕ) : admissible F q 0 := by
  refine ⟨le_rfl,zero_le_one,?_⟩
  intro N
  let G := Palette.empty 3 (Fin N)
  have P : JoinPartition F G (Fin q) := {
    color := fun _ => none
    independent := fun _ _ ht => (Finset.notMem_empty _ ht).elim
    data_free := fun i e => (empty_free (hF i) _ ⟨e⟩).elim }
  exact ⟨N,le_rfl,G,rainbow_empty,⟨P⟩,by simpa only [zero_mul] using hasMinCodegree_zero G⟩

theorem admissible_bddAbove (F : ∀ i, Palette 3 (C i)) (q : ℕ) :
    BddAbove {d | admissible F q d} := ⟨1,fun _ hd => hd.2.1⟩

theorem le_capacity {F : ∀ i, Palette 3 (C i)} {q : ℕ} {d : ℝ}
    (hd : admissible F q d) : d ≤ capacity F q := le_csSup (admissible_bddAbove F q) hd

theorem capacity_nonneg {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) (q : ℕ) : 0 ≤ capacity F q :=
  le_capacity (admissible_zero hF q)

theorem capacity_le {F : ∀ i, Palette 3 (C i)}
    (hF : ∀ i, (F i).tuples.Nonempty) {q : ℕ} {b : ℝ}
    (h : ∀ d, admissible F q d → d ≤ b) : capacity F q ≤ b :=
  csSup_le ⟨0,admissible_zero hF q⟩ h

theorem capacity_le_density_of_outside
    (F : ∀ i, Palette 3 (C i)) (hF : ∀ i, (F i).tuples.Nonempty)
    {J : Type w} {D : J → Type z} (B : ∀ j, Palette 3 (D j)) (q : ℕ)
    (hout : ∀ j, ¬ Nonempty (JoinPartition F (B j) (Fin q))) :
    capacity F q ≤ DirectedDensity.density B := by
  apply capacity_le hF
  intro d hd
  apply DirectedDensity.le_density
  refine ⟨hd.1,hd.2.1,?_⟩
  intro N
  obtain ⟨n,hn,G,hR,⟨P⟩,hG⟩ := hd.2.2 N
  exact ⟨n,hn,G,hR,fun j => P.free_of_outside (hout j),hG⟩

theorem psi_admissible_le_capacity
    (F : ∀ i, Palette 3 (C i)) (hF : ∀ i, (F i).tuples.Nonempty)
    (q : ℕ) {a : ℝ} (ha : DirectedDensity.admissible F a) :
    psi q a ≤ capacity F q := by
  by_contra hn
  obtain ⟨b,hdb,hbp⟩ := exists_between (lt_of_not_ge hn)
  have hb0 := (capacity_nonneg hF q).trans hdb.le
  have hb1 := hbp.le.trans (psi_le_one q ha.2.1)
  have hbd := le_capacity ⟨hb0,hb1,DirectedDensity.exists_join_host_below_psi F q ha hbp⟩
  exact (not_le_of_gt hdb) hbd

theorem psi_le_capacity
    (F : ∀ i, Palette 3 (C i)) (hF : ∀ i, (F i).tuples.Nonempty) (q : ℕ) :
    psi q (DirectedDensity.density F) ≤ capacity F q := by
  by_contra hn
  have hlt : capacity F q < psi q (DirectedDensity.density F) := lt_of_not_ge hn
  obtain ⟨a,ha,hacut⟩ := DirectedDensity.exists_admissible_gt hF
    (show DirectedDensity.density F-(psi q (DirectedDensity.density F)-capacity F q) <
      DirectedDensity.density F by linarith only [hlt])
  have haa := DirectedDensity.le_density ha
  have hdena := psi_denominator_ge_one q ha.2.1
  have hdenb := psi_denominator_ge_one q (DirectedDensity.density_le_one hF)
  have hprod : 1 ≤ (1+(q : ℝ)*(1-a))*(1+(q : ℝ)*(1-DirectedDensity.density F)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdena) (sub_nonneg.mpr hdenb),hdena,hdenb]
  have hdiff : psi q (DirectedDensity.density F)-psi q a ≤ DirectedDensity.density F-a := by
    rw [psi_sub_psi q ha.2.1 (DirectedDensity.density_le_one hF)]
    exact div_le_self (sub_nonneg.mpr haa) hprod
  have halower := psi_admissible_le_capacity F hF q ha
  linarith only [hacut,hdiff,halower]

theorem capacity_eq_psi (F : FiniteDirectedFamily) (q : ℕ) :
    capacity F.relation q = psi q (DirectedDensity.density F.relation) := by
  apply le_antisymm
  · rw [← DirectedTree.density_iterate F q]
    exact capacity_le_density_of_outside F.relation F.has_tuple
      (DirectedTree.iterate F q).relation q (DirectedTree.no_joinPartition_iterate F q)
  · exact psi_le_capacity F.relation F.has_tuple q

end SingletonTransfer.DirectedJoinDensity
