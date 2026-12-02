module

public import SingletonTransfer.Constructions.DirectedJoinDegree
public import SingletonTransfer.Palette.CompletionInduced
public import SingletonTransfer.Density.Directed

/-! Actual rounded joins establish the rational lower bound for every directed
forbidden family outside the corresponding join class. -/

@[expose] public section

noncomputable section
namespace SingletonTransfer.DirectedDensity

open Palette

universe u v w z
variable {ι : Type u} {C : ι → Type v} {J : Type w} {D : J → Type z}

theorem exists_join_host_below_psi
    (F : ∀ i, Palette 3 (C i)) (q : ℕ)
    {a b : ℝ} (ha : admissible F a) (hb : b < psi q a) :
    ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ ∃ G : Palette 3 (Fin n),
      G.Rainbow ∧ Nonempty (JoinPartition F G (Fin q)) ∧ G.HasMinCodegree (b*n) := by
  classical
  intro N
  obtain ⟨K,hK⟩ := exists_nat_ge (2/(psi q a-b))
  obtain ⟨n,hn,G,hR,hfree,hG⟩ := ha.2.2 (max N K)
  have hNn : N ≤ n := (le_max_left _ _).trans hn
  have hKn : K ≤ n := (le_max_right _ _).trans hn
  let t := ⌊(1-a)*(n : ℝ)⌋₊
  let H := DirectedJoin.relation G q t
  let m := Fintype.card (DirectedJoin.Vertex (Fin n) q t)
  let e := (Fintype.equivFin (DirectedJoin.Vertex (Fin n) q t)).symm
  have hnm : n ≤ m := by
    dsimp [m]
    rw [DirectedJoin.vertex_card,Fintype.card_fin]
    omega
  have hgapm : 2 ≤ (psi q a-b)*m := by
    have hbound := hK.trans (Nat.cast_le.mpr (hKn.trans hnm))
    have hh := (div_le_iff₀ (sub_pos.mpr hb)).mp hbound
    simpa only [mul_comm] using hh
  have hH : H.HasMinCodegree (psi q a*m-2) := by
    apply DirectedJoin.hasMinCodegree_rounded G q t ha.2.1
      (by simpa only [Fintype.card_fin] using hG)
    · simpa only [Fintype.card_fin] using
        Nat.floor_le (mul_nonneg (sub_nonneg.mpr ha.2.1) (Nat.cast_nonneg n (α := ℝ)))
    · simpa only [Fintype.card_fin] using (Nat.sub_one_lt_floor ((1-a)*(n : ℝ))).le
  have hHb : H.HasMinCodegree (b*m) := hH.mono (by nlinarith only [hgapm])
  let part := DirectedJoin.partition F G q t hfree
  refine ⟨m,hNn.trans hnm,H.clone e,(DirectedJoin.rainbow G q t hR).clone e,?_,
    hHb.cloneEquiv e⟩
  exact ⟨part.comap (cloneEmbedding H e.toEmbedding)⟩

theorem realizable_below_psi_of_outside
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j)) (q : ℕ)
    (hout : ∀ j, ¬ Nonempty (JoinPartition F (B j) (Fin q)))
    {a b : ℝ} (ha : admissible F a) (hb : b < psi q a) : realizable B b := by
  intro N
  obtain ⟨n,hn,G,hR,⟨P⟩,hG⟩ := exists_join_host_below_psi F q ha hb N
  exact ⟨n,hn,G,hR,fun j => P.free_of_outside (hout j),hG⟩

theorem psi_admissible_le_density_of_outside
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hB : ∀ j, (B j).tuples.Nonempty) (q : ℕ)
    (hout : ∀ j, ¬ Nonempty (JoinPartition F (B j) (Fin q)))
    {a : ℝ} (ha : admissible F a) : psi q a ≤ density B := by
  by_contra hn
  obtain ⟨b,hdb,hbp⟩ := exists_between (lt_of_not_ge hn)
  have hb0 := (density_nonneg hB).trans hdb.le
  have hb1 := hbp.le.trans (psi_le_one q ha.2.1)
  have hbd := le_density ⟨hb0,hb1,realizable_below_psi_of_outside F B q hout ha hbp⟩
  exact (not_le_of_gt hdb) hbd

theorem psi_le_density_of_outside
    (F : ∀ i, Palette 3 (C i)) (B : ∀ j, Palette 3 (D j))
    (hF : ∀ i, (F i).tuples.Nonempty) (hB : ∀ j, (B j).tuples.Nonempty) (q : ℕ)
    (hout : ∀ j, ¬ Nonempty (JoinPartition F (B j) (Fin q))) :
    psi q (density F) ≤ density B := by
  by_contra hn
  have hlt : density B < psi q (density F) := lt_of_not_ge hn
  obtain ⟨a,ha,hacut⟩ := exists_admissible_gt hF
    (show density F-(psi q (density F)-density B) < density F by linarith only [hlt])
  have haa := le_density ha
  have hdena := psi_denominator_ge_one q ha.2.1
  have hdenb := psi_denominator_ge_one q (density_le_one hF)
  have hprod : 1 ≤ (1+(q : ℝ)*(1-a))*(1+(q : ℝ)*(1-density F)) := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr hdena) (sub_nonneg.mpr hdenb),hdena,hdenb]
  have hdiff : psi q (density F)-psi q a ≤ density F-a := by
    rw [psi_sub_psi q ha.2.1 (density_le_one hF)]
    exact div_le_self (sub_nonneg.mpr haa) hprod
  have halower := psi_admissible_le_density_of_outside F B hB q hout ha
  linarith only [hacut,hdiff,halower]

end SingletonTransfer.DirectedDensity
