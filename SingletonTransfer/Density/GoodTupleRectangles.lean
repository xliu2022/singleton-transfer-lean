module

public import SingletonTransfer.Hypergraph.GeneralCodegree

/-! # Genuine large-neighborhood tuples inherit lower rectangle density -/

@[expose] public section

noncomputable section

namespace SingletonTransfer

open scoped BigOperators

attribute [local instance] Classical.propDecidable

universe u

variable {k : ℕ} {V : Type u} [Fintype V] [DecidableEq V]

namespace TestSystem

def rectangleRelations (S : TestSystem k) (f : Fin k) (hf : Avoids S f)
    (Z : OtherPositions f → Finset V) : Relations S V := fun U =>
  Fintype.piFinset fun i : U.val => Z ⟨i.val, fun h => hf U.val U.property (h ▸ i.property)⟩

theorem prefixDomain_rectangleRelations (S : TestSystem k) (f : Fin k) (hf : Avoids S f)
    (hc : CoversOthers S f) (Z : OtherPositions f → Finset V) :
    prefixDomain S (rectangleRelations S f hf Z) f hf = Fintype.piFinset Z := by
  ext x
  simp only [mem_prefixDomain, rectangleRelations, Fintype.mem_piFinset]
  constructor
  · intro hx i
    obtain ⟨U, hU, hi⟩ := hc i
    exact hx ⟨U, hU⟩ ⟨i.val, hi⟩
  · intro hx U i
    exact hx _

end TestSystem

namespace KGraph

open TestSystem

def goodPrefixes (G : KGraph k V) (f : Fin k) (c : ℝ) :
    Finset (OtherPositions f → V) :=
  Finset.univ.filter fun x => c * Fintype.card V ≤ (G.completions f x).card

theorem goodPrefixes_injective {G : KGraph k V} {f : Fin k} {c : ℝ}
    (hc : 0 < c) (hn : 0 < Fintype.card V)
    {x : OtherPositions f → V} (hx : x ∈ G.goodPrefixes f c) : Function.Injective x := by
  have hpos : 0 < (G.completions f x).card := by
    exact_mod_cast lt_of_lt_of_le (mul_pos hc (Nat.cast_pos.mpr hn)) (Finset.mem_filter.mp hx).2
  obtain ⟨v, hv⟩ := Finset.card_pos.mp hpos
  exact injective_of_mem_completions hv

theorem edgeCount_le_goodPrefixes (G : KGraph k V) {S : TestSystem k}
    (Q : Relations S V) (f : Fin k) (hf : Avoids S f) (c : ℝ) :
    (edgeCount G S Q : ℝ) ≤
      c * Fintype.card V * (prefixDomain S Q f hf).card +
        (1 - c) * Fintype.card V *
          ((G.goodPrefixes f c ∩ prefixDomain S Q f hf).card : ℝ) := by
  let K := prefixDomain S Q f hf
  let P := G.goodPrefixes f c
  have hrow (x : OtherPositions f → V) : ((G.completions f x).card : ℝ) ≤
      if x ∈ P then (Fintype.card V : ℝ) else c * Fintype.card V := by
    by_cases hx : x ∈ P
    · rw [ite_eq_left hx]
      exact_mod_cast G.completions_card_le f x
    · rw [ite_eq_right hx]
      have hnot : ¬ c * Fintype.card V ≤ ((G.completions f x).card : ℝ) := by
        intro h
        exact hx (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
      exact (lt_of_not_ge hnot).le
  have hsum := Finset.sum_le_sum (fun x (_ : x ∈ K) => hrow x)
  rw [Finset.sum_ite] at hsum
  simp only [Finset.sum_const, nsmul_eq_mul] at hsum
  have hsplit : ((K.filter fun x => x ∈ P).card : ℝ) +
      ((K.filter fun x => x ∉ P).card : ℝ) = K.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not (s := K) (fun x => x ∈ P)
  have hfilter : K.filter (fun x => x ∈ P) = P ∩ K := by
    ext x
    simp [and_comm]
  rw [hfilter] at hsum hsplit
  have he : (edgeCount G S Q : ℝ) = ∑ x ∈ K, ((G.completions f x).card : ℝ) := by
    exact_mod_cast G.edgeCount_eq_sum_completions Q f hf
  rw [he]
  change _ ≤ c * Fintype.card V * K.card +
    (1 - c) * Fintype.card V * ((P ∩ K).card : ℝ)
  nlinarith [congrArg (fun z : ℝ => c * (Fintype.card V : ℝ) * z) hsplit]

/-- The good ordered tuples have rectangle density `(d-c)/(1-c)` and
error `η/(1-c)`, exactly as required by the rational tree argument. -/
theorem TestDense.goodPrefixes_rectangle {G : KGraph k V} {S : TestSystem k}
    {d η c : ℝ} (hG : G.TestDense S d η) (hc : c < 1)
    (hn : 0 < Fintype.card V) (f : Fin k) (hf : Avoids S f) (hcover : CoversOthers S f)
    (Z : OtherPositions f → Finset V) :
    ((d - c) / (1 - c)) * (Fintype.piFinset Z).card -
      (η / (1 - c)) * (Fintype.card V : ℝ) ^ (k - 1) ≤
        (G.goodPrefixes f c ∩ Fintype.piFinset Z).card := by
  let Q := rectangleRelations S f hf Z
  have hmain := hG Q
  have hupper := G.edgeCount_le_goodPrefixes Q f hf c
  rw [card_domain_eq Q f hf, prefixDomain_rectangleRelations S f hf hcover Z,
    Nat.cast_mul] at hmain
  rw [prefixDomain_rectangleRelations S f hf hcover Z] at hupper
  have hn' : (0 : ℝ) < Fintype.card V := Nat.cast_pos.mpr hn
  have hk : 1 ≤ k := by have := f.isLt; omega
  have hpow : (Fintype.card V : ℝ) ^ k =
      (Fintype.card V : ℝ) ^ (k - 1) * Fintype.card V := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
  rw [hpow] at hmain
  have hbase : (d - c) * (Fintype.piFinset Z).card -
      η * (Fintype.card V : ℝ) ^ (k - 1) ≤
        ((G.goodPrefixes f c ∩ Fintype.piFinset Z).card : ℝ) * (1 - c) := by
    apply (mul_le_mul_iff_left₀ hn').mp
    nlinarith
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← sub_div]
  exact (div_le_iff₀ (sub_pos.mpr hc)).mpr hbase

end KGraph

end SingletonTransfer
