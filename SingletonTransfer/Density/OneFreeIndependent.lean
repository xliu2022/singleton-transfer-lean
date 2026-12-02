module

public import SingletonTransfer.Density.OneFreeRestriction
public import SingletonTransfer.Constructions.FamilyJoinPartition

/-! # Quantitative bounds on independent parts with one free coordinate -/

@[expose] public section

namespace SingletonTransfer.KGraph

open TestSystem

universe u

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

/-- Testing all covered coordinates inside an independent set gives an exact
finite polynomial inequality, including the original additive error. -/
theorem TestDense.independent_count_bound {G : KGraph k V} {S : TestSystem k}
    {d η : ℝ} (hG : G.TestDense S d η) (Z : Finset V) (hZ : G.Independent Z)
    (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    (d * Fintype.card V - ((Fintype.card V : ℝ) - Z.card)) *
        (Z.card : ℝ) ^ (k - 1) ≤ η * (Fintype.card V : ℝ) ^ k := by
  let Q : Relations S Z := Relations.full S
  let e : Z ↪ V := Function.Embedding.subtype (· ∈ Z)
  have hmain := hG (Q.push e)
  have he := edgeCount_push_subtype_le G Z Q f hf hc
  have he0 : edgeCount (G.induce Z) S Q = 0 := by
    rw [hZ.induce_eq_empty, edgeCount_empty_graph]
  rw [he0, zero_add] at he
  have he' : (edgeCount G S (Q.push e) : ℝ) ≤
      ((Fintype.card V : ℝ) - Z.card) * (Z.card : ℝ) ^ (k - 1) := by
    rw [show (Z.card : ℝ) ^ (k - 1) = (prefixDomain S Q f hf).card by
      rw [show Q = Relations.full S from rfl, card_prefixDomain_full,
        Fintype.card_coe, Nat.cast_pow]]
    rw [← Nat.cast_sub (Finset.card_le_univ Z)]
    exact_mod_cast he
  rw [card_domain_eq _ f hf, card_prefixDomain_push Q e f hf hc,
    show Q = Relations.full S from rfl, card_prefixDomain_full,
    Fintype.card_coe, Nat.cast_mul, Nat.cast_pow] at hmain
  nlinarith

/-- The independent-part fraction satisfies `(u-(1-d))u^(k-1) ≤ η`. -/
theorem TestDense.independent_fraction_bound {G : KGraph k V} {S : TestSystem k}
    {d η : ℝ} (hG : G.TestDense S d η) (Z : Finset V) (hZ : G.Independent Z)
    (hn : 0 < Fintype.card V) (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    ((Z.card : ℝ) / Fintype.card V - (1 - d)) *
        ((Z.card : ℝ) / Fintype.card V) ^ (k - 1) ≤ η := by
  have hfinite := hG.independent_count_bound Z hZ f hf hc
  have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have hk : 1 ≤ k := by have := f.isLt; omega
  have hpow : (Fintype.card V : ℝ) ^ k =
      (Fintype.card V : ℝ) ^ (k - 1) * Fintype.card V := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  have heq : (((Z.card : ℝ) / Fintype.card V - (1 - d)) *
      ((Z.card : ℝ) / Fintype.card V) ^ (k - 1)) * (Fintype.card V : ℝ) ^ k =
      (d * Fintype.card V - ((Fintype.card V : ℝ) - Z.card)) *
        (Z.card : ℝ) ^ (k - 1) := by
    rw [hpow, div_pow]
    field_simp
    ring
  apply (mul_le_mul_iff_left₀ (pow_pos hn' k)).mp
  rw [heq]
  exact hfinite

/-- A prescribed error scale gives a uniform linear upper bound on every
independent part, with no limiting subsequence. -/
theorem TestDense.independent_fraction_le {G : KGraph k V} {S : TestSystem k}
    {d η ε : ℝ} (hG : G.TestDense S d η) (hd : d ≤ 1) (hε : 0 < ε)
    (hη : η ≤ ε ^ k) (Z : Finset V) (hZ : G.Independent Z)
    (hn : 0 < Fintype.card V) (f : Fin k) (hf : Avoids S f) (hc : CoversOthers S f) :
    (Z.card : ℝ) / Fintype.card V ≤ 1 - d + ε := by
  have hbound := hG.independent_fraction_bound Z hZ hn f hf hc
  by_contra hle
  have hu : 1 - d + ε < (Z.card : ℝ) / Fintype.card V := lt_of_not_ge hle
  have huε : ε ≤ (Z.card : ℝ) / Fintype.card V := by linarith
  have hpow := pow_le_pow_left₀ hε.le huε (k - 1)
  have hfactor : ε < (Z.card : ℝ) / Fintype.card V - (1 - d) := by linarith
  have hprod : ε * ε ^ (k - 1) <
      ((Z.card : ℝ) / Fintype.card V - (1 - d)) *
        ((Z.card : ℝ) / Fintype.card V) ^ (k - 1) := by
    exact (mul_lt_mul_of_pos_right hfactor (pow_pos hε _)).trans_le
      (mul_le_mul_of_nonneg_left hpow (hε.le.trans hfactor.le))
  have hk : 1 ≤ k := by have := f.isLt; omega
  have heq : ε * ε ^ (k - 1) = ε ^ k := by
    rw [← pow_succ', Nat.sub_add_cancel hk]
  rw [heq] at hprod
  linarith

end SingletonTransfer.KGraph
