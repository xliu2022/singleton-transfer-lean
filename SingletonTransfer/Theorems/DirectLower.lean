module

public import SingletonTransfer.Density.Codegree
public import SingletonTransfer.Constructions.CodegreeJoinFree

/-!
# The lower bound for the direct codegree transformation

The proof uses the actual rounded finite join and the actual recursive
obstruction. The absolute error of two disappears in arbitrarily large hosts.
-/

@[expose] public section

namespace SingletonTransfer

open ThreeGraph CodegreeDensity

universe u
variable {V : Type u} [DecidableEq V] [Fintype V]

/-- Every density strictly below the transformed input is realized by the join. -/
theorem direct_realizable_below_psi (F : ThreeGraph V) (q : ℕ) {a b : ℝ}
    (ha : admissible F a) (hb : b < psi q a) : realizable (Direct.graph F q) b := by
  intro N
  have hgap : 0 < psi q a - b := sub_pos.mpr hb
  obtain ⟨K, hK⟩ := exists_nat_ge (2 / (psi q a - b))
  obtain ⟨n, hn, G, hfree, hG⟩ := ha.2.2 (max N K)
  let t := ⌊(1 - a) * (n : ℝ)⌋₊
  let H := CodegreeJoin.graph G q t
  let m := Fintype.card (JoinVertex (Fin n) q t)
  have hnm : n ≤ m := by
    dsimp [m]
    simp only [CodegreeJoin.vertex_card, Fintype.card_fin]
    exact Nat.le_add_right _ _
  have hNm : N ≤ m := (le_trans (le_max_left N K) hn).trans hnm
  have hKm : K ≤ m := (le_trans (le_max_right N K) hn).trans hnm
  have hratio : 2 / (psi q a - b) ≤ (m : ℝ) := hK.trans (by exact_mod_cast hKm)
  have htwo : (2 : ℝ) ≤ (psi q a - b) * m := by
    have hh := (div_le_iff₀ hgap).mp hratio
    nlinarith
  have hH : H.HasMinCodegree (psi q a * m - 2) := by
    apply CodegreeJoin.hasMinCodegree_rounded G q t ha.1 ha.2.1
    · simpa only [Fintype.card_fin] using hG
    · simpa only [Fintype.card_fin] using Nat.floor_le
        (mul_nonneg (sub_nonneg.mpr ha.2.1) (Nat.cast_nonneg n))
    · simpa only [Fintype.card_fin] using (Nat.sub_one_lt_floor ((1 - a) * (n : ℝ))).le
  have hHb : H.HasMinCodegree (b * m) := hH.mono (by nlinarith [htwo])
  have hHfree : H.Free (Direct.graph F q) := CodegreeJoin.free_direct F G q t hfree
  let e := Fintype.equivFin (JoinVertex (Fin n) q t)
  refine ⟨m, hNm, H.relabel e, ?_, ?_⟩
  · exact (ThreeGraph.free_relabel e).mpr hHfree
  · exact (ThreeGraph.hasMinCodegree_relabel H e _).mpr hHb

/-- A finite-join lower bound for each admissible input density. -/
theorem psi_admissible_le_direct_density (F : ThreeGraph V) (q : ℕ)
    (hF : F.edges.Nonempty) {a : ℝ} (ha : admissible F a) :
    psi q a ≤ density (Direct.graph F q) := by
  have hD := Direct.graph_edges_nonempty F q hF
  have hD0 := density_nonneg hD
  by_contra h
  have hlt : density (Direct.graph F q) < psi q a := lt_of_not_ge h
  let b := (density (Direct.graph F q) + psi q a) / 2
  have hb0 : 0 ≤ b := by
    have hp0 := psi_nonneg q ha.1 ha.2.1
    dsimp [b]
    linarith
  have hb1 : b ≤ 1 := by
    have hp1 := psi_le_one q ha.2.1
    dsimp [b]
    linarith
  have hbb : b < psi q a := by dsimp [b]; linarith
  have hbr := direct_realizable_below_psi F q ha hbb
  have hbd := le_density (F := Direct.graph F q) ⟨hb0, hb1, hbr⟩
  dsimp [b] at hbd
  linarith

/-- The lower half of Theorem 4.25, for the explicitly defined threshold. -/
theorem direct_density_lower (F : ThreeGraph V) (q : ℕ) (hF : F.edges.Nonempty) :
    psi q (density F) ≤ density (Direct.graph F q) := by
  have hF1 := density_le_one hF
  by_contra h
  have hlt : density (Direct.graph F q) < psi q (density F) := lt_of_not_ge h
  have ha_cut : density F - (psi q (density F) - density (Direct.graph F q)) <
      density F := by linarith
  obtain ⟨a, ha, hacut⟩ := exists_admissible_gt hF ha_cut
  have haF : a ≤ density F := le_density ha
  have hda := psi_denominator_ge_one q ha.2.1
  have hdb := psi_denominator_ge_one q hF1
  have hprod : 1 ≤ (1 + (q : ℝ) * (1 - a)) *
      (1 + (q : ℝ) * (1 - density F)) := by
    nlinarith [mul_nonneg
      (show 0 ≤ (1 + (q : ℝ) * (1 - a)) - 1 by linarith)
      (show 0 ≤ (1 + (q : ℝ) * (1 - density F)) - 1 by linarith)]
  have hdiff : psi q (density F) - psi q a ≤ density F - a := by
    rw [psi_sub_psi q ha.2.1 hF1]
    exact div_le_self (sub_nonneg.mpr haF) hprod
  have halower := psi_admissible_le_direct_density F q hF ha
  linarith

end SingletonTransfer
